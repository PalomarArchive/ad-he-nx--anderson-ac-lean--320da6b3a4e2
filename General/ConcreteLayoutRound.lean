module

public import General.RoundPass
public import General.ConcreteLayoutFinal

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Physical interpretation of an adapted round. If the round starts at the
damped Schur matrix and installs the specified scalar field, the local
success certificates match the actual split sweep. Both the installed
ordinary field and the terminal field use this same identification.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes.Round
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j : ℕ} {g H C E : ℝ} {S : Finset (Torus d m)}
variable [Nonempty ↥S] {B : StageBoxes d m j g H S}
variable {W : Split P (rarity d)} {U : Anchors d m g} {R : B.Round U W C}
variable {h : R.Adapted} (F : Table h) (ω : Sample d m)

theorem committed_split (hc : Consistent F)
    {V V₀ : CMat (Torus d m)} {r : ↥S → ℂ} {ξ : Torus d m → ℝ} {t θ : ℝ}
    (ht : t = level g j m) (hθ : R.θ = θ)
    (hM : R.M₀ ω = SolS78.activeSchur V₀ S - Matrix.diagonal (fun x => (t:ℂ) * r x))
    (hr : R.r ω = r) (hv : outputs F ω = (fun x => ξ x.val))
    (hbefore : V₀ = before V S ξ θ) :
    B.Committed W (visits F ω) (split V S r ξ t θ) C := by
  subst t
  exact committed_pass F ω hc _ rfl hθ
    (hM.trans (start_matrix V V₀ r ξ θ hbefore).symm) hr hv

theorem committed_ordinary (hc : Consistent F)
    (p : Potential (Torus d m)) (hS : S = p.live)
    {r : ↥S → ℂ} {ξ : Torus d m → ℝ}
    (hθ : R.θ = fraction g j m)
    (hM : R.M₀ ω = SolS78.activeSchur (Potential.grid p.V - (E:ℂ) • 1) S -
      Matrix.diagonal (fun x => (level g j m : ℂ) * r x))
    (hr : R.r ω = r) (hv : outputs F ω = (fun x => ξ x.val)) :
    B.Committed W (visits F ω)
      (split (Potential.grid (p.advance g j m ξ).V - (E:ℂ) • 1) S r ξ
        (level g j m) (fraction g j m)) C := by
  refine committed_split F ω hc rfl hθ hM hr hv ?_
  rw [hS]
  exact advance_before p g E j ξ

theorem committed_final {m : ℕ} {S : Finset (Torus d m)} [Nonempty ↥S]
    {B : StageBoxes d m m g H S} {U : Anchors d m g} {R : B.Round U W C}
    {h : R.Adapted} (F : Table h) (ω : Sample d m) (hc : Consistent F)
    (p : Potential (Torus d m)) (hS : S = p.live) {r : ↥S → ℂ}
    (hθ : R.θ = 1/2)
    (hM : R.M₀ ω = SolS78.activeSchur (Potential.grid p.V - (E:ℂ) • 1) S -
      Matrix.diagonal (fun x => (2*height g m : ℂ) * r x))
    (hr : R.r ω = r) (hv : outputs F ω = (fun x => residualInput W g ω x.val))
    (ht : Potential.Tracks W g ω.2 m p) (hp : p.pending = ∅) :
    B.Committed W (visits F ω) (Sweep.residual W g E ω S r) C := by
  have he : 2 * height g m = level g m m := by
    rw [level,← height_eq R.start,two_mul]
  have hM' : R.M₀ ω = SolS78.activeSchur (Potential.grid p.V - (E:ℂ) • 1) S -
      Matrix.diagonal (fun x => ((2*height g m : ℝ):ℂ) * r x) := by simpa using hM
  refine committed_split F ω hc he hθ hM' hr hv ?_
  rw [hS]
  exact residual_before ht hp

end Anderson.Scheduling.Schedule.Replay.StageBoxes.Round
