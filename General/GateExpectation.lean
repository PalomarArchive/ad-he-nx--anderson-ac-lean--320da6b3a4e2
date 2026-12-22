module

public import General.RetainedGate

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Masked conditional expectations under the law of the retained history. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set AndersonAC.S45
open scoped ENNReal Classical

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem gate_expectation {R E : Set (Experiment α ι)} (hR : 0 < (W.random Q ι).real R)
    {m : MeasurableSpace (Experiment α ι)}
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Experiment α ι)))
    (he : MeasurableSet[Prod.instMeasurableSpace] E) {f : Experiment α ι → ℝ}
    (hf : Measurable[Prod.instMeasurableSpace] f) {B a : ℝ} (hb : 0 ≤ B)
    (hbf : ∀ᵐ ω ∂W.conditioned Q R, ω ∈ E → |f ω| ≤ B)
    (h : ∀ A, MeasurableSet[m] A → 0 < (W.random Q ι).real ((A ∩ E) ∩ R) →
      (∫ ω, f ω ∂W.conditioned Q ((A ∩ E) ∩ R)) = a) :
    (W.conditioned Q R)[E.indicator f | m] =ᵐ[W.conditioned Q R]
      fun ω => a * (W.conditioned Q R)[E.indicator (fun _ => (1:ℝ)) | m] ω := by
  let μ := W.conditioned Q R
  letI : IsProbabilityMeasure μ := W.conditioned_prob Q hR
  let g := E.indicator (fun _ => (1:ℝ))
  have hg : Integrable g μ := (integrable_const _).indicator he
  have hci : Integrable (μ[g | m]) μ := integrable_condExp
  have hcm : StronglyMeasurable[m] (μ[g | m]) := stronglyMeasurable_condExp
  have hi : Integrable (E.indicator f) μ := by
    refine Integrable.of_bound (hf.indicator he).aestronglyMeasurable B ?_
    filter_upwards [hbf] with ω hω
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw,Real.norm_eq_abs]
      exact hω hw
    · rw [indicator_of_notMem hw,norm_zero]
      exact hb
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hi
    (fun _ _ _ => (hci.const_mul a).integrableOn) ?_
    (stronglyMeasurable_const.mul hcm).aestronglyMeasurable).symm
  intro A hA _
  rw [integral_const_mul, setIntegral_condExp hm hg hA]
  unfold g
  rw [setIntegral_indicator he,setIntegral_indicator he,
    W.subevent_integral Q ((hm _ hA).inter he) hR (h A hA),setIntegral_const,
    smul_eq_mul,mul_one,mul_comm]

end Anderson.Split
