module

public import General.MonitorJ
public import General.MonitorL

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Four Hermitian monitors for one state. The live ports are a subset
of an arbitrary finite ambient set. The monitored inner set need not
coincide with the ports that still survive at this step. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory S45 Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {P H : Type} [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H]
variable {D : ℕ}

inductive Channel (L : Finset P) (H : Type) (D : ℕ) : MonitorKind → Type
  | kernel (I : Finset P) (e : I ⊕ I ↪ Fin D) : Channel L H D .matrix
  | laplace (e : H ⊕ H ↪ Fin D) : Channel L H D .matrix
  | lag (w : L) (e : Fin 2 ↪ Fin D) : Channel L H D .lag
  | row (w : L) (e : Fin 2 ↪ Fin D) : Channel L H D .row
  | silent (kind : MonitorKind) : Channel L H D kind

variable {L : Finset P} {kind : MonitorKind}

def Channel.read (q : Channel L H D kind) (t : ℝ) (s : State L) (cols : Finset L)
    (B : Matrix L H ℝ) (x : L) (z : ℝ) : CMat (Fin D) :=
  match q with
  | .kernel I e => ΦJ_a2 I e L (Jinc t s x z)
  | .laplace e => ΦL_a2 e (pullback B (Linc t s x z))
  | .lag w e => ΦS_a2 D e (lagInc t s x z w)
  | .row w e => ΦR_a2 D e (fourthProxy t s cols w x z / rowCap t)
  | .silent _ => 0

theorem Channel.hermitian (q : Channel L H D kind) (t : ℝ) (s : State L) (cols : Finset L)
    (B : Matrix L H ℝ) (x : L) (z : ℝ) : (q.read t s cols B x z).IsHermitian := by
  cases q with
  | kernel I e =>
    exact padInto_isHermitian _ e _ (AgentS45.dilation_square_proof
      (compressJ I L (Jinc t s x z))).1
  | laplace e =>
    exact padInto_isHermitian _ e _ (AgentS45.dilation_square_proof
      ((pullback B (Linc t s x z)).map (fun a : ℝ => (a : ℂ)))).1
  | lag w e => exact padInto_isHermitian _ e _ (scalarDilation_isHermitian (lagInc t s x z w))
  | row w e =>
    exact padInto_isHermitian _ e _
      (scalarBlock_isHermitian (fourthProxy t s cols w x z / rowCap t))
  | silent _ => exact Matrix.isHermitian_zero

structure Rates {ι : Type} (S : Finset ι) (t v U C : ℝ) (kind : MonitorKind)
    (f : ι → ℝ → CMat (Fin D)) : Prop where
  mean : ∀ ρ : ι → Measure ℝ, (∀ x, IsProbabilityMeasure (ρ x)) →
    (∀ x ∈ S, MomentLaw (ρ x) v U id) →
    ‖∑ x ∈ S, ∫ z, f x z ∂ρ x‖ ≤ C * monitorBias t kind / logFactor t
  stack : ∀ z : ι → ℝ, (∀ x ∈ S, |z x| ≤ U * Real.sqrt v) →
    (∑ x ∈ S, (f x (z x))^2) ≤ (C * monitorVariance t kind / logFactor t) • (1 : CMat (Fin D))
  jump : ∀ x ∈ S, ∀ z, |z| ≤ U * Real.sqrt v → ‖f x z‖ ≤ C * monitorJump t kind

end AndersonAC.Monitor
