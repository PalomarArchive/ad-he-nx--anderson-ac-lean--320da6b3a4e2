module

public import General.TagValue
public import General.FinalInput
public import General.ScaleWindow
public import General.SharpIntegral

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Plug the actual tagged and exterior-site inputs into the moment
hypotheses, keeping the small variance deficit explicit. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Seeds Sharp AndersonAC.S45
open scoped ENNReal

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem conditioned_ae {A : Set (Experiment α ι)} {f : Experiment α ι → Prop}
    (h : ∀ᵐ ω ∂W.random Q ι, f ω) : ∀ᵐ ω ∂W.conditioned Q A, f ω :=
  Measure.ae_smul_measure (ae_restrict_of_ae h) _

theorem selected_mark {A : Set (Experiment α ι)} {i : ι} (hA : Hidden i A)
    (hp : 0 < (W.random Q ι).real A) {g : ℝ} (hg : 0 < g) (m : ℕ) :
    ScalarLaw (W.conditioned Q A) (initial g m) (1 - height g m / initial g m)
      (max 1 W.τ.R) (fun ω => g * mark i ω) := by
  have ht : 0 < initial g m := by unfold initial height; positivity
  have hη : 0 < height g m := by unfold height; positivity
  have hi : Integrable (fun x => x^2) W.τ.μ := by
    simpa [W.τm] using W.τ.centered_sq_int
  have hv : (∫ x, x^2 ∂W.τ.μ) = 1 := by
    simpa [Law.variance,W.τm] using W.τv
  refine ⟨measurable_const.mul (W.mark_preserves Q i).measurable, ?_, ?_, ?_,
    sub_le_self _ (div_nonneg hη.le ht.le)⟩
  · rw [integral_const_mul,W.mark_expected Q hA hp W.τ.id_int]
    change g * W.τ.mean = 0
    rw [W.τm,mul_zero]
  · simp_rw [mul_pow]
    rw [integral_const_mul,W.mark_expected Q hA hp hi,hv,sub_mul,div_mul_cancel₀ _ ht.ne']
    unfold initial
    ring
  · have hs := (W.mark_preserves Q i).quasiMeasurePreserving.ae W.τ.support
    filter_upwards [W.conditioned_ae Q (A := A) hs] with ω hw
    rw [abs_mul,abs_of_pos hg,mul_comm]
    exact mul_le_mul (hw.trans (le_max_right _ _)) (Real.le_sqrt_of_sq_le
      (le_add_of_nonneg_right hη.le)) hg.le (zero_le_one.trans (le_max_left _ _))

theorem selected_exterior {A : Set (Experiment α ι)} {i : ι}
    (hp : 0 < (W.random Q ι).real A) {k : ℕ} (hA : Before i k A)
    {g η : ℝ} (hg : 0 < g) (hs : g ≤ 1/2) (hη : 0 ≤ η) (hle : η ≤ residual g k) :
    ScalarLaw (W.conditioned Q A) (residual g k + η) (1 - η / (residual g k + η))
      (loss W.C (residual g k + η)) (fun ω => W.reveal.clearing g k (seeds i ω)) := by
  have ht := add_pos_of_pos_of_nonneg (residual_pos hg k) hη
  obtain ⟨hm,hv⟩ := W.selected_clearing Q hp hA g
  refine ⟨(W.reveal.clearing_input g k).measurable.comp (W.seeds_preserve Q i).measurable,
    hm,?_,ae_of_all _ ?_,sub_le_self _ (div_nonneg hη ht.le)⟩
  · rw [hv,sub_mul,div_mul_cancel₀ _ ht.ne',one_mul,add_sub_cancel_right]
  · intro ω
    have hh := W.reveal.clearing_bound W.pos hg hs hη hle (seeds i ω)
    apply hh.trans
    unfold Realization.allowance loss
    have hc := W.pos
    nlinarith [show 0 ≤ W.C * Real.sqrt (residual g k + η) *
      (1 + Real.log (residual g k + η)⁻¹)^2 by positivity]

end Anderson.Split
