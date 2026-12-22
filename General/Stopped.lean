module

public import General.ExposureSlots
public import General.PortRates
public import General.SlotCover

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A physical ordered trial. All slot probabilities except the uniform
permutation choice follow from the exposure protocol. This file converts
the three analytic rates to a crossing estimate. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Seeds Sharp AndersonAC.S45 AndersonAC.AgentS45
open AndersonAC.Monitor Set LogLoss
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

structure Stopped (A F : Set (Experiment α ι)) (g v C : ℝ) (j m D : ℕ) where
  n : ℕ
  M : ℕ
  s : ℕ
  T : W.Protocol Q A g v j m M (Fin n)
  kind : Fin s → MonitorKind
  dim : Fin s → ℕ
  eval : ∀ i : Fin s, ℕ → Experiment α ι → Fin n → ℝ → CMat (Fin (dim i))
  measurable : ∀ i k x, @StronglyMeasurable ((Experiment α ι) × ℝ) (CMat (Fin (dim i))) _
    ((T.filtration k).prod (borel ℝ)) (fun a => eval i k a.1 x a.2)
  hermitian : ∀ i k ω x z, (eval i k ω x z).IsHermitian
  positive : 0 < M
  size : (M : ℝ) ≤ C * power (level g j m) (-6 * (D : ℝ))
  dimensions : (∑ i, (dim i : ℝ)) ≤ C * power (level g j m) (-6 * (D : ℝ))
  detects : ∀ ω ∈ A ∩ F, ∃ i N, monitorBudget (level g j m) (kind i) <
    ‖partialSum (rawOf (M := M) T.run T.slot T.ξ eval i) N ω‖

variable {W Q} {A F : Set (Experiment α ι)} {g v C : ℝ} {j m D : ℕ}

theorem Stopped.cover {Z : ℝ} (T : W.Stopped Q A F g v C j m D)
    (hA : MeasurableSet A) (hp : 0 < (W.random Q ι).real A)
    (hg : 0 < g) (hs : g ≤ 1/2) (hj : startDepth g ≤ j) (hm : j ≤ m)
    (ht : level g j m < 1) (hC : 1 ≤ C) (hZ : C ≤ Z)
    (h : ∀ i k, k < T.M → ∀ ω, T.T.run k ω = true →
      Rates (T.T.remaining k ω) (level g j m) v (W.inputConstant*logFactor (level g j m)^2)
        (Z*logFactor (level g j m)^16) (T.kind i) (T.eval i k ω)) :
    W.RawCover Q D 16 Z (level g j m) A F := by
  have ht0 := level_pos hg j m
  have hl := (at_small ht0 ht.le).1
  have hZ' : C ≤ Z * logFactor (level g j m)^16 :=
    hZ.trans (le_mul_of_one_le_right (zero_le_one.trans (hC.trans hZ)) (one_le_pow₀ hl))
  have hgrow := mul_le_mul_of_nonneg_right hZ'
    (show 0 ≤ power (level g j m) (-6 * (D:ℝ)) from Real.rpow_nonneg ht0.le _)
  exact W.cover_of_slots Q hp T.T.filtration T.n T.s T.M D 16 (level g j m) Z v _
    T.kind T.dim T.T.run T.T.remaining T.T.slot T.T.ξ T.eval ⟨ht0,ht⟩ (hC.trans hZ')
    (T.T.law hA hp hg hs hj hm ht.le) T.T.size T.measurable T.hermitian
    (fun i k hk ω hω => (h i k hk ω hω).mean)
    (fun i k hk ω hω => (h i k hk ω hω).stack)
    (fun i k hk ω hω => (h i k hk ω hω).jump)
    T.positive (T.size.trans hgrow) (T.dimensions.trans hgrow) T.detects

end Anderson.Split
