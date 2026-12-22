module

public import General.SharpPointwise

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! An error bound cubic in the normalized input costs only one power
of its maximum size in expectation. -/
noncomputable section
namespace Anderson.Sharp
open MeasureTheory AndersonAC.S45

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure ScalarLaw (μ : Measure Ω) (t V L : ℝ) (ξ : Ω → ℝ) : Prop where
  measurable : Measurable ξ
  mean : (∫ ω, ξ ω ∂μ) = 0
  variance : (∫ ω, ξ ω ^ 2 ∂μ) = V*t
  bounded : ∀ᵐ ω ∂μ, |ξ ω| ≤ L * Real.sqrt t
  upper : V ≤ 1

theorem scalar_of_moment {t L : ℝ} {ξ : Ω → ℝ} (h : MomentLaw μ t L ξ) :
    ScalarLaw μ t 1 L ξ :=
  ⟨h.measurable,h.mean,by rw [one_mul]; exact h.variance,h.bounded,le_rfl⟩

structure Normal (μ : Measure Ω) (v : Ω → ℝ) (L V : ℝ) : Prop where
  upper : V ≤ 1
  large : 1 ≤ L
  bound : ∀ᵐ ω ∂μ, |v ω| ≤ L
  integrable : Integrable v μ
  square : Integrable (fun ω => v ω ^ 2) μ
  mean : (∫ ω, v ω ∂μ) = 0
  variance : (∫ ω, v ω ^ 2 ∂μ) = V

theorem normal_of_scalar {t L V : ℝ} (ht : 0 < t) (hL : 1 ≤ L) {ξ : Ω → ℝ}
    (hM : ScalarLaw μ t V L ξ) : Normal μ (fun ω => ξ ω / Real.sqrt t) L V := by
  let v (ω : Ω) := ξ ω / Real.sqrt t
  have he := Real.sqrt_pos.mpr ht
  have hm : Measurable v := hM.measurable.div_const _
  have hb : ∀ᵐ ω ∂μ, |v ω| ≤ L := by
    filter_upwards [hM.bounded] with ω hw
    dsimp only [v]
    rw [abs_div,abs_of_pos he]
    exact (div_le_iff₀ he).mpr hw
  refine ⟨hM.upper,hL,hb,Integrable.of_bound hm.aestronglyMeasurable L ?_,
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (L^2) ?_,?_,?_⟩
  · simpa only [Real.norm_eq_abs] using hb
  · filter_upwards [hb] with ω hw
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hw _
  · simp [div_eq_mul_inv,integral_mul_const,hM.mean]
  · simp_rw [div_pow, Real.sq_sqrt ht.le,div_eq_mul_inv]
    rw [integral_mul_const,hM.variance,mul_assoc,mul_inv_cancel₀ ht.ne',mul_one]

variable {L V : ℝ} {v : Ω → ℝ}

theorem Normal.error (h : Normal μ v L V) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Ω → E} (hf : Integrable f μ) (hg : Integrable g μ) {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ᵐ ω ∂μ, ‖f ω - g ω‖ ≤ b * cubic (v ω)) :
    ‖(∫ ω, f ω ∂μ) - (∫ ω, g ω ∂μ)‖ ≤ 2*b*L := by
  rw [← integral_sub hf hg]
  have hi : Integrable (fun ω => b*L * (1 + v ω^2)) μ :=
    ((integrable_const (1:ℝ)).add h.square).const_mul _
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [he,h.bound] with ω hw hv
    rw [mul_assoc]
    exact hw.trans (mul_le_mul_of_nonneg_left (cubic_le h.large hv) hb)
  · rw [integral_const_mul,integral_add (integrable_const _) h.square,h.variance]
    have hL : 0 ≤ L := zero_le_one.trans h.large
    simp only [integral_const,probReal_univ,one_smul]
    nlinarith [mul_le_mul_of_nonneg_left h.upper (mul_nonneg hb hL)]

theorem Normal.base (h : Normal μ v L V) (ε : ℝ) (r g : ℂ) :
    Integrable (fun ω => (v ω:ℂ) + (ε:ℂ) * (r - g * (v ω:ℂ)^2)) μ ∧
    (∫ ω, (v ω:ℂ) + (ε:ℂ) * (r - g * (v ω:ℂ)^2) ∂μ) = (ε:ℂ) * (r-g*(V:ℂ)) := by
  have h₁ : Integrable (fun ω => (v ω:ℂ)) μ := h.integrable.ofReal
  have h₂ : Integrable (fun ω => (v ω:ℂ)^2) μ := by
    simp_rw [← Complex.ofReal_pow]
    exact h.square.ofReal
  have h₃ : Integrable (fun ω => r - g * (v ω:ℂ)^2) μ := (integrable_const r).sub (h₂.const_mul g)
  refine ⟨h₁.add (h₃.const_mul (ε:ℂ)),?_⟩
  rw [integral_add h₁ (h₃.const_mul (ε:ℂ)),integral_const_mul,
    integral_sub (integrable_const _) (h₂.const_mul _),integral_const_mul,
    integral_complex_ofReal, h.mean]
  simp_rw [← Complex.ofReal_pow]
  rw [integral_complex_ofReal,h.variance]
  simp

end Anderson.Sharp
