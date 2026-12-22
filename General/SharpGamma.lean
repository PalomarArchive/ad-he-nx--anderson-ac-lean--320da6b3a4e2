module

public import General.SharpIntegral
public import General.LogGamma

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The three scalar moment estimates with a single power of the
normalized envelope. In the application L is proportional to log². -/
noncomputable section
namespace Anderson.Sharp
open MeasureTheory AndersonAC.S45 LogLoss

variable {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

structure Statistics (μ : Measure Ω) (t V K : ℝ) (s : AndersonAC.S45.State I)
    (x : I) (ξ : Ω → ℝ) : Prop where
  pointwise : ∀ᵐ ω ∂μ, ‖gamma t s x (ξ ω)‖ ≤ K ∧
    1 + ((ξ ω : ℂ) + t * s.r x) * s.g x x ≠ 0
  centered : ‖(∫ ω, gamma t s x (ξ ω) ∂μ) -
    (Real.sqrt t:ℂ) * (s.r x - s.g x x * (V:ℂ))‖ ≤ K * t
  second : ‖(∫ ω, gamma t s x (ξ ω) ^ 2 ∂μ) - (V:ℂ)‖ ≤ K * Real.sqrt t
  norm_second : |(∫ ω, ‖gamma t s x (ξ ω)‖ ^ 2 ∂μ) - V| ≤ K * Real.sqrt t

set_option maxHeartbeats 1300000 in
theorem statistics {C L t V : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (ht : 0 < t) (hsmall : Real.sqrt t * L < (4*C^2)⁻¹)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : AndersonAC.S45.State I)
    (x : I) (ξ : Ω → ℝ) (hs : ‖s.g x x‖ + ‖s.r x‖ ≤ C) (hM : ScalarLaw μ t V L ξ) :
    Statistics μ t V (60*C^5*L) s x ξ := by
  let ε := Real.sqrt t
  let v (ω : Ω) := ξ ω / ε
  let f (ω : Ω) := gamma t s x (ξ ω)
  have he : 0 < ε := Real.sqrt_pos.mpr ht
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hv : Normal μ v L V := normal_of_scalar ht hL hM
  have hp := hv.bound.mono fun ω hw => pointwise s x hC hL ht he (Real.sq_sqrt ht.le)
    hsmall (mul_div_cancel₀ (ξ ω) he.ne') hw hs
  have hξ := hM.measurable
  have hm : Measurable f := by unfold f gamma; fun_prop
  have hb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ 4*C*L := hp.mono fun _ hw => hw.2.1
  have hi : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable _ hb
  have hi₂ : Integrable (fun ω => f ω^2) μ := by
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((4*C*L)^2) ?_
    filter_upwards [hb] with ω hw
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw _
  have hi₃ : Integrable (fun ω => ‖f ω‖^2) μ := by
    simpa only [norm_pow] using hi₂.norm
  have hcost : 2 * (30*C^4*ε) * L ≤ 60*C^5*L * ε := by
    have hh : C^4 ≤ C^5 := pow_le_pow_right₀ hC (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ ε * L by positivity)]
  constructor
  · filter_upwards [hp] with ω hw
    have h5 : C ≤ C^5 := le_self_pow₀ hC (by norm_num)
    exact ⟨hw.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le),hw.1⟩
  · obtain ⟨hi',heq⟩ := hv.base ε (s.r x) (s.g x x)
    have h := hv.error hi hi' (b := 10*C^5*t) (by positivity)
      (hp.mono fun _ hw => hw.2.2.1)
    rw [heq] at h
    exact h.trans (by nlinarith [show 0 ≤ C^5*t*L by positivity])
  · have hi' : Integrable (fun ω => (v ω:ℂ)^2) μ := by
      simp_rw [← Complex.ofReal_pow]
      exact hv.square.ofReal
    have h := hv.error hi₂ hi' (b := 30*C^4*ε) (by positivity)
      (hp.mono fun _ hw => hw.2.2.2.2.1)
    have hh : (∫ ω, (v ω:ℂ)^2 ∂μ) = (V:ℂ) := by
      simp_rw [← Complex.ofReal_pow]
      rw [integral_complex_ofReal, hv.variance]
    rw [hh] at h
    exact h.trans hcost
  · have h := hv.error hi₃ hv.square (b := 30*C^4*ε) (by positivity) (by
      filter_upwards [hp] with ω hw
      rw [Real.norm_eq_abs]
      exact hw.2.2.2.2.2)
    rw [Real.norm_eq_abs,hv.variance] at h
    exact h.trans hcost

theorem gamma_estimate {C L t : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (ht : 0 < t) (hsmall : Real.sqrt t * L < (4*C^2)⁻¹)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : AndersonAC.S45.State I)
    (x : I) (ξ : Ω → ℝ) (hs : ‖s.g x x‖ + ‖s.r x‖ ≤ C) (hM : MomentLaw μ t L ξ) :
    GammaEstimate μ t (60*C^5*L) s x ξ := by
  have ha := statistics hC hL ht hsmall μ s x ξ hs (scalar_of_moment hM)
  refine ⟨ha.pointwise,?_,by simpa using ha.second,ha.norm_second⟩
  have hz : s.z t x = -((Real.sqrt t:ℂ) * (s.r x - s.g x x)) := by
    change (Real.sqrt t:ℂ) * (s.g x x - s.r x) = _
    ring
  rw [hz,← sub_eq_add_neg]
  simpa only [Complex.ofReal_one,mul_one] using ha.centered

end Anderson.Sharp
