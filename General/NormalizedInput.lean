module

public import General.PhysicalInputs
public import General.StageSmall

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A common envelope for the independent tagged marks, scaled ordinary
updates, exact clearings and terminal update. It is expressed relative
to the true variance, as required by the ordered slot law. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Seeds Sharp AndersonAC.S45 LogLoss

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

def inputConstant : ℝ := max (4*W.C) (2 * max 1 W.τ.R)

theorem inputConstant_ge : 1 ≤ W.inputConstant := by
  apply le_trans _ (le_max_right _ _)
  linarith [le_max_left (1:ℝ) W.τ.R]

theorem loss_twice {t : ℝ} :
    2 * loss W.C t ≤ W.inputConstant * logFactor t^2 := by
  rw [loss,logFactor,one_div,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [inputConstant,show (2:ℝ)*2=4 by norm_num] using
      (le_max_left (4*W.C) (2 * max 1 W.τ.R))) (sq_nonneg _)

theorem loss_once {t : ℝ} :
    loss W.C t ≤ W.inputConstant * logFactor t^2 := by
  have hh := W.loss_twice (t := t)
  have hc := W.pos
  have hl : 0 ≤ loss W.C t := by unfold loss; positivity
  linarith

theorem normalize_subtracted {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {v η L B : ℝ} {ξ : Ω → ℝ} (hv : 0 < v) (he : 0 ≤ η) (hη : η ≤ v)
    (hl : 0 ≤ L) (hB : 2*L ≤ B)
    (h : ScalarLaw μ (v + η) (1 - η / (v + η)) L ξ) : MomentLaw μ v B ξ := by
  refine ⟨h.measurable,h.mean,?_,?_⟩
  · rw [h.variance,sub_mul,div_mul_cancel₀ _ (by positivity),one_mul,add_sub_cancel_right]
  · have hs : Real.sqrt (v + η) ≤ 2 * Real.sqrt v := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hv.le]
      linarith
    filter_upwards [h.bounded] with ω hw
    exact hw.trans ((mul_le_mul_of_nonneg_left hs hl).trans (by
      rw [← mul_assoc,mul_comm L]
      exact mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _)))

theorem normalize_fixed {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {v L B : ℝ} {ξ : Ω → ℝ} (hB : L ≤ B) (h : MomentLaw μ v L ξ) : MomentLaw μ v B ξ := by
  refine ⟨h.measurable,h.mean,h.variance,?_⟩
  filter_upwards [h.bounded] with ω hw
  exact hw.trans (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))

theorem mark_moment {i : ι} {A : Set (Experiment α ι)} (hA : Hidden i A)
    (hp : 0 < (W.random Q ι).real A) {g : ℝ} (hg : 0 < g) {m : ℕ}
    (hm : startDepth g ≤ m) (ht : initial g m ≤ 1) :
    MomentLaw (W.conditioned Q A) (g^2) (W.inputConstant * logFactor (initial g m)^2)
      (fun ω => g * mark i ω) := by
  have hi : 0 < initial g m := by unfold initial height; positivity
  have hl := (at_small hi ht).1
  have hη : height g m ≤ g^2 := by
    rw [height_eq hm]
    simpa [Scales.residual] using residual_antitone g (Nat.zero_le (m-startDepth g))
  refine normalize_subtracted (η := height g m) (by positivity) (by unfold height; positivity)
    hη (zero_le_one.trans (le_max_left _ _)) ?_ (W.selected_mark Q hA hp hg m)
  exact (le_max_right _ _).trans (le_mul_of_one_le_right
    (zero_le_one.trans W.inputConstant_ge) (one_le_pow₀ hl))

theorem clear_moment {i : ι} {A : Set (Experiment α ι)} {k : ℕ} (hA : Before i k A)
    (hp : 0 < (W.random Q ι).real A) {g η : ℝ} (hg : 0 < g) (hs : g ≤ 1/2)
    (he : 0 ≤ η) (hη : η ≤ residual g k) :
    MomentLaw (W.conditioned Q A) (residual g k)
      (W.inputConstant * logFactor (residual g k + η)^2)
      (fun ω => W.reveal.clearing g k (seeds i ω)) := by
  have hC := W.pos
  exact normalize_subtracted (residual_pos hg k) he hη (by unfold loss; positivity)
    W.loss_twice (W.selected_exterior Q hp hA hg hs he hη)

end Anderson.Split
