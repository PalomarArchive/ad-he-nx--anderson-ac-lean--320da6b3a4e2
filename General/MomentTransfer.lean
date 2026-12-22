module

public import AndersonAC.S45.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Portions adapted from Yao Xu, anderson-ac-lean4, Apache 2.0.
   The numerical monitor estimates apply to variable moments and no binary sampler. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section Analysis

theorem integral_pi_eval_a2 {L E : Type*} [Fintype L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : L → Measure ℝ) [∀ v, IsProbabilityMeasure (ρ v)] (v : L) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (ρ v)) :
    ∫ ω, f (ω v) ∂(Measure.pi ρ) = ∫ z, f z ∂(ρ v) := by
  have hmp := MeasureTheory.measurePreserving_eval (μ := ρ) v
  rw [← hmp.map_eq] at hf
  rw [← hmp.map_eq]
  exact (integral_map (measurable_pi_apply v).aemeasurable hf).symm

theorem momentLaw_pi_a2 {L : Type*} [Fintype L] (ρ : L → Measure ℝ)
    [∀ v, IsProbabilityMeasure (ρ v)] (v : L) {t c C : ℝ} (h : S45.MomentLaw (ρ v) t c id)
    (hcC : c ≤ C) : S45.MomentLaw (Measure.pi ρ) t C (fun ω => ω v) where
  measurable := measurable_pi_apply v
  mean := by
    rw [integral_pi_eval_a2 ρ v (f := fun z => z) measurable_id.aestronglyMeasurable]
    exact h.mean
  variance := by
    rw [integral_pi_eval_a2 ρ v (f := fun z => z ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable]
    exact h.variance
  bounded := by
    have hmp := MeasureTheory.measurePreserving_eval (μ := ρ) v
    have hb : ∀ᵐ z ∂(Measure.map (Function.eval v) (Measure.pi ρ)), |z| ≤ C * Real.sqrt t := by
      rw [hmp.map_eq]
      filter_upwards [h.bounded] with z hz
      exact hz.trans (mul_le_mul_of_nonneg_right hcC (Real.sqrt_nonneg t))
    exact ae_of_ae_map (measurable_pi_apply v).aemeasurable hb

/-- The two-point law `±√t` with equal weights. -/
def twoPoint (t : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (Real.sqrt t) + Measure.dirac (-Real.sqrt t))

instance twoPoint_isProb (t : ℝ) : IsProbabilityMeasure (twoPoint t) := by
  constructor
  rw [twoPoint, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero (by norm_num)

theorem integral_twoPoint (t : ℝ) (f : ℝ → ℝ) :
    ∫ z, f z ∂(twoPoint t) = 2⁻¹ * (f (Real.sqrt t) + f (-Real.sqrt t)) := by
  rw [twoPoint, integral_smul_measure,
    integral_add_measure (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top),
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

theorem momentLaw_twoPoint {t C : ℝ} (ht : 0 ≤ t) (hC : 1 ≤ C) :
    S45.MomentLaw (twoPoint t) t C id where
  measurable := measurable_id
  mean := by
    rw [integral_twoPoint]
    simp
  variance := by
    rw [integral_twoPoint]
    simp only [id, neg_sq, Real.sq_sqrt ht]
    ring
  bounded := by
    have hb : |Real.sqrt t| ≤ C * Real.sqrt t := by
      rw [abs_of_nonneg (Real.sqrt_nonneg t)]
      exact le_mul_of_one_le_left (Real.sqrt_nonneg t) hC
    have hb' : |-Real.sqrt t| ≤ C * Real.sqrt t := by rw [abs_neg]; exact hb
    refine Measure.ae_smul_measure ?_ _
    rw [ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr hb
    · rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr hb'

/-- Means of fixed real-linear images of increments under a product law. -/
theorem mean_transfer_a2 {L E G : Type*} [Fintype L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (ρ : L → Measure ℝ) [∀ v, IsProbabilityMeasure (ρ v)] (S : Finset L)
    (F : L → ℝ → E) (hFm : ∀ v, AEStronglyMeasurable (F v) (ρ v))
    (Bd : ℝ) (hFb : ∀ v ∈ S, ∀ᵐ z ∂(ρ v), ‖F v z‖ ≤ Bd) (Φ : E →L[ℝ] G) :
    ∑ v ∈ S, ∫ z, Φ (F v z) ∂(ρ v) = Φ (∑ v ∈ S, ∫ ω, F v (ω v) ∂(Measure.pi ρ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [integral_pi_eval_a2 ρ v (hFm v)]
  exact ContinuousLinearMap.integral_comp_comm Φ (Integrable.of_bound (hFm v) Bd (hFb v hv))

/-- A real-linear map on a finite-dimensional space as a continuous linear map. -/
def clmOf_a2 {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hsmul : ∀ (c : ℝ) a, f (c • a) = c • f a) :
    E →L[ℝ] G :=
  LinearMap.toContinuousLinearMap { toFun := f, map_add' := hadd, map_smul' := hsmul }

theorem clmOf_a2_apply {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hsmul : ∀ (c : ℝ) a, f (c • a) = c • f a) (e : E) :
    clmOf_a2 f hadd hsmul e = f e := rfl

end Analysis


end AndersonAC.Monitor
