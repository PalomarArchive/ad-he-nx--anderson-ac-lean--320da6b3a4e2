module

public import General.Model

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Quantitative variance bounds, standardization, and the product pushforward.
The normalizing factors depend on the law. -/
noncomputable section
namespace Anderson.Law
open MeasureTheory Set Filter
open scoped ENNReal

variable (P : Law)

def variance : ℝ := ∫ x, (x - P.mean) ^ 2 ∂P.μ
def sigma : ℝ := Real.sqrt P.variance

theorem id_int : Integrable (fun x => x) P.μ := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable P.R ?_
  simpa only [Real.norm_eq_abs] using P.support

theorem mean_bound : |P.mean| ≤ P.R := by
  have h := norm_integral_le_of_norm_le_const (μ := P.μ) (f := fun x => x)
    (C := P.R) (by simpa only [Real.norm_eq_abs] using P.support)
  simpa only [mean, Real.norm_eq_abs, probReal_univ, mul_one] using h

theorem centered_bound : ∀ᵐ x ∂P.μ, |x - P.mean| ≤ 2 * P.R := by
  filter_upwards [P.support] with x hx
  exact (abs_sub x P.mean).trans (by linarith [P.mean_bound])

theorem centered_sq_int : Integrable (fun x => (x - P.mean) ^ 2) P.μ := by
  refine Integrable.of_bound (((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable)
    ((2 * P.R) ^ 2) ?_
  filter_upwards [P.centered_bound] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (hx.trans (le_abs_self _))

theorem interval_bound (a b : ℝ) (h : a ≤ b) :
    P.μ.real (Icc a b) ≤ P.B * (b - a) := by
  have hu := P.density (Icc a b)
  rw [Measure.smul_apply, smul_eq_mul, Real.volume_Icc, ← ENNReal.ofReal_mul P.Bpos.le] at hu
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (mul_nonneg P.Bpos.le (sub_nonneg.mpr h))] at ht
  exact ht

/-- At most one half of the mass fits within 1/(4B) of the mean. -/
theorem variance_lower : 1 / (32 * P.B ^ 2) ≤ P.variance := by
  have hB := P.Bpos
  let r := 1 / (4 * P.B)
  have hr : 0 < r := by unfold r; positivity
  let J := Icc (P.mean - r) (P.mean + r)
  have hn : P.μ.real J ≤ 1 / 2 := by
    refine (P.interval_bound _ _ (by linarith : P.mean - r ≤ P.mean + r)).trans ?_
    unfold r
    field_simp
    linarith
  have ho : 1 / 2 ≤ P.μ.real Jᶜ := by
    rw [measureReal_compl (show MeasurableSet J from measurableSet_Icc), probReal_univ]
    linarith
  have hh : MeasurableSet Jᶜ := measurableSet_Icc.compl
  have hle : (∫ x, Jᶜ.indicator (fun _ => r^2) x ∂P.μ) ≤ P.variance := by
    refine integral_mono_ae ((integrable_const _).indicator hh) P.centered_sq_int ?_
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Jᶜ
    · rw [indicator_of_mem hx]
      apply sq_le_sq.mpr
      rw [abs_of_pos hr]
      by_contra! hsmall
      obtain ⟨hl, hh'⟩ := abs_lt.mp hsmall
      exact hx (show x ∈ J from ⟨by linarith, by linarith⟩)
    · rw [indicator_of_notMem hx]
      exact sq_nonneg _
  rw [integral_indicator_const _ hh, smul_eq_mul] at hle
  have he : 1 / (32 * P.B ^ 2) = 1 / 2 * r ^ 2 := by
    unfold r
    field_simp
    ring
  exact he.le.trans ((mul_le_mul_of_nonneg_right ho (sq_nonneg r)).trans hle)

theorem variance_upper : P.variance ≤ P.R ^ 2 := by
  have hi : Integrable (fun x => x ^ 2) P.μ := by
    refine Integrable.of_bound (continuous_id.pow 2).aestronglyMeasurable (P.R ^ 2) ?_
    filter_upwards [P.support] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hs : (∫ x, x ^ 2 ∂P.μ) ≤ P.R ^ 2 := by
    have hu := integral_mono_ae hi (integrable_const (P.R ^ 2))
      (P.support.mono fun _ hx => sq_le_sq.mpr (hx.trans (le_abs_self _)))
    simpa using hu
  have he : (fun x => (x - P.mean) ^ 2) =
      fun x => x ^ 2 - (2 * P.mean) * x + P.mean ^ 2 := by funext; ring
  have hsub : Integrable (fun x => x ^ 2 - 2 * P.mean * x) P.μ :=
    hi.sub (P.id_int.const_mul _)
  rw [variance, he, integral_add hsub (integrable_const _),
    integral_sub hi (P.id_int.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  change (∫ x, x ^ 2 ∂P.μ) - 2 * P.mean * P.mean + P.mean ^ 2 ≤ P.R ^ 2
  linarith [sq_nonneg P.mean]

theorem variance_pos : 0 < P.variance :=
  lt_of_lt_of_le (by have := P.Bpos; positivity) P.variance_lower

theorem sigma_pos : 0 < P.sigma := Real.sqrt_pos.mpr P.variance_pos

theorem sigma_sq : P.sigma ^ 2 = P.variance := Real.sq_sqrt P.variance_pos.le

theorem sigma_le : P.sigma ≤ P.R := by
  have hs := Real.sqrt_le_sqrt P.variance_upper
  rwa [Real.sqrt_sq P.Rpos.le] at hs

def center (x : ℝ) := (x - P.mean) / P.sigma

theorem center_meas : Measurable P.center :=
  (measurable_id.sub measurable_const).div_const _

def standard : Law where
  μ := P.μ.map P.center
  prob := inferInstance
  R := 2 * P.R / P.sigma
  Rpos := div_pos (mul_pos (by norm_num) P.Rpos) P.sigma_pos
  support := by
    have hm : MeasurableSet {s : ℝ | |s| ≤ 2 * P.R / P.sigma} :=
      measurableSet_le continuous_abs.measurable measurable_const
    rw [ae_map_iff P.center_meas.aemeasurable hm]
    filter_upwards [P.centered_bound] with x hx
    rw [center, abs_div, abs_of_pos P.sigma_pos]
    exact div_le_div_of_nonneg_right hx P.sigma_pos.le
  B := P.B * P.sigma
  Bpos := mul_pos P.Bpos P.sigma_pos
  density := by
    refine Measure.le_iff.mpr fun S hS => ?_
    rw [Measure.map_apply P.center_meas hS, Measure.smul_apply, smul_eq_mul]
    refine (P.density _).trans ?_
    rw [Measure.smul_apply, smul_eq_mul]
    have he : P.center ⁻¹' S = (fun x => x + (-P.mean)) ⁻¹'
        ((fun y => y * P.sigma⁻¹) ⁻¹' S) := by
      ext x
      simp only [mem_preimage, center, sub_eq_add_neg, div_eq_mul_inv]
    rw [he, measure_preimage_add_right, Real.volume_preimage_mul_right (inv_ne_zero P.sigma_pos.ne'),
      inv_inv, abs_of_pos P.sigma_pos, ENNReal.ofReal_mul P.Bpos.le, mul_assoc]

theorem standard_mean : P.standard.mean = 0 := by
  change (∫ y, y ∂P.μ.map P.center) = 0
  rw [integral_map (f := fun y : ℝ => y) P.center_meas.aemeasurable measurable_id.aestronglyMeasurable]
  unfold center
  rw [integral_div, integral_sub P.id_int (integrable_const _), integral_const,
    probReal_univ, one_smul]
  exact (show (P.mean - P.mean) / P.sigma = 0 by simp)

theorem standard_variance : P.standard.variance = 1 := by
  rw [variance, P.standard_mean]
  simp only [sub_zero]
  change (∫ y, y ^ 2 ∂P.μ.map P.center) = 1
  rw [integral_map (f := fun y : ℝ => y ^ 2) P.center_meas.aemeasurable (continuous_id.pow 2).aestronglyMeasurable]
  simp only [center, div_pow]
  rw [integral_div, P.sigma_sq]
  exact div_self P.variance_pos.ne'

theorem center_iid (d : ℕ) :
    MeasurePreserving (fun ω : Config d => fun i => P.center (ω i))
      (P.iid d) (P.standard.iid d) where
  measurable := Measurable.of_eval fun i => P.center_meas.comp (measurable_pi_apply i)
  map_eq := Measure.infinitePi_map_pi (fun _ : Site d => P.μ)
    (f := fun _ => P.center) (fun _ => P.center_meas)

end Anderson.Law

end

/-! Restore the original coupling and mean on the same product space. -/
noncomputable section
namespace Anderson
open MeasureTheory

theorem H_normalized (P : Law) (g : ℝ) (d : ℕ) :
    ∀ᵐ ω ∂P.iid d,
      H P g ω = H P.standard (g * P.sigma) (fun i => P.center (ω i)) +
        algebraMap ℝ (Operator d) (g * P.mean) := by
  have hstd := (P.center_iid d).quasiMeasurePreserving.ae
    (H_ae_formula P.standard (g * P.sigma) d)
  filter_upwards [H_ae_formula P g d, hstd] with ω ho hs
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext x
  rw [ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply, ho, hs,
    Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul]
  have he : g * ω x = g * P.sigma * P.center (ω x) + g * P.mean := by
    have hz := P.sigma_pos.ne'
    unfold Law.center
    field_simp
    ring
  rw [he, Complex.ofReal_add, add_mul, add_assoc]

end Anderson
