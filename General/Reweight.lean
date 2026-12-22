module

public import General.Restore

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The density split in Lemma 2. Both output distributions are actual
probability measures on ℝ, with the input mean and variance. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Filter Topology Pruning Moments
open scoped ENNReal

/-- Occupied descendants have a quantitative lower mass bound. -/
structure RegularTree (P : Law) (I : Cell) (a : ℝ) : Prop where
  pos : 0 < a
  full : ∀ᵐ x ∂P.μ, x ∈ I.region
  floor : ∀ {j : ℕ} {J : Cell}, Desc I j J → 0 < P.μ.real J.region →
    floorMass a j J ≤ P.μ.real J.region

namespace Moments
variable {P : Law} {t : ℝ}

/-- A submeasure with proportional zeroth, first and second moments. -/
structure Portion (P : Law) (t : ℝ) where
  μ : Measure ℝ
  pos : 0 < t
  le : μ ≤ P.μ
  raw_eq : ∀ i, raw μ i = t * raw P.μ i

instance (Q : Portion P t) : IsFiniteMeasure Q.μ := isFiniteMeasure_of_le P.μ Q.le

theorem raw_zero (μ : Measure ℝ) : raw μ 0 = μ.real univ := by
  simp [raw, feature]

theorem real_total (Q : Portion P t) : Q.μ.real univ = t := by
  simpa only [raw_zero, probReal_univ, mul_one] using Q.raw_eq 0

def Portion.law (Q : Portion P t) : Law where
  μ := ENNReal.ofReal t⁻¹ • Q.μ
  prob := by
    rw [isProbabilityMeasure_iff_real, measureReal_ennreal_smul_apply, real_total,
      ENNReal.toReal_ofReal (inv_nonneg.mpr Q.pos.le), inv_mul_cancel₀ Q.pos.ne']
  R := P.R
  Rpos := P.Rpos
  support := P.support.filter_mono
    ((Measure.absolutelyContinuous_of_le Q.le).smul_left _).ae_le
  B := t⁻¹ * P.B
  Bpos := mul_pos (inv_pos.mpr Q.pos) P.Bpos
  density := by
    intro S
    have h := (Q.le S).trans (P.density S)
    rw [Measure.smul_apply, smul_eq_mul] at h
    rw [Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr Q.pos.le), mul_assoc]
    exact mul_le_mul_right h _

theorem Portion.scaled (Q : Portion P t) : ENNReal.ofReal t • Q.law.μ = Q.μ := by
  change ENNReal.ofReal t • ENNReal.ofReal t⁻¹ • Q.μ = Q.μ
  rw [smul_smul, ← ENNReal.ofReal_mul Q.pos.le, mul_inv_cancel₀ Q.pos.ne',
    ENNReal.ofReal_one, one_smul]

theorem Portion.moments (Q : Portion P t) (i : Fin 3) : raw Q.law.μ i = raw P.μ i := by
  change (∫ x, feature i x ∂ENNReal.ofReal t⁻¹ • Q.μ) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Q.pos.le), smul_eq_mul]
  change t⁻¹ * raw Q.μ i = _
  rw [Q.raw_eq, inv_mul_cancel_left₀ Q.pos.ne']

theorem Portion.mean (Q : Portion P t) : Q.law.mean = P.mean := by
  simpa [raw, feature, Law.mean] using Q.moments 1

theorem Portion.variance (Q : Portion P t) : Q.law.variance = P.variance := by
  have he : (∫ x, x^2 ∂Q.law.μ) = ∫ x, x^2 ∂P.μ := Q.moments 2
  rw [Q.law.raw_second, P.raw_second, Q.mean] at he
  exact add_right_cancel he

def Portion.rest (Q : Portion P t) (ht : t < 1) : Portion P (1-t) where
  μ := P.μ - Q.μ
  pos := sub_pos.mpr ht
  le := Measure.sub_le
  raw_eq := by
    intro i
    have hi := P.continuous_int (feature_cont i)
    have hsum : raw (P.μ - Q.μ) i + raw Q.μ i = raw P.μ i := by
      unfold raw
      rw [← integral_add_measure (hi.mono_measure Measure.sub_le) (hi.mono_measure Q.le),
        Measure.sub_add_cancel_of_le Q.le]
    rw [Q.raw_eq] at hsum
    linarith

theorem Portion.decompose (Q : Portion P t) (ht : t < 1) :
    P.μ = ENNReal.ofReal t • Q.law.μ + ENNReal.ofReal (1-t) • (Q.rest ht).law.μ := by
  rw [Q.scaled, (Q.rest ht).scaled, add_comm]
  exact (Measure.sub_add_cancel_of_le Q.le).symm

theorem component (P : Law) (ht : 0 < t) (ht' : t < 1) :
    ∃ (Q : Portion P t) (a : ℝ), RegularTree Q.law (root P) a := by
  obtain ⟨n,hinv,hb⟩ := ((gram_eventually P).and (weight_bounds P t ht ht')).exists
  let S := kept P n
  let w : ℝ → ℝ := fun x => t + quad (coefficients P t n) x
  let f : ℝ → ℝ≥0∞ := S.indicator (fun x => ENNReal.ofReal (w x))
  let ν := P.μ.withDensity f
  have hS : MeasurableSet S := kept_meas P n
  have hw : Continuous w := continuous_const.add (quad_cont _)
  have hf : Measurable f := hw.measurable.ennreal_ofReal.indicator hS
  have hupper : ν ≤ P.μ.restrict S := by
    rw [← withDensity_indicator_one hS]
    apply withDensity_mono
    apply ae_of_all
    intro x
    by_cases hx : x ∈ S
    · simp only [f, indicator_of_mem hx, Pi.one_apply]
      exact ENNReal.ofReal_le_one.mpr (hb x hx).2
    · simp only [f, indicator_of_notMem hx, le_refl]
  have hlower : ENNReal.ofReal (t/2) • P.μ.restrict S ≤ ν := by
    rw [← withDensity_const, ← withDensity_indicator hS]
    apply withDensity_mono
    apply ae_of_all
    intro x
    by_cases hx : x ∈ S
    · simp only [f, indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (hb x hx).1
    · simp only [f, indicator_of_notMem hx, le_refl]
  have hraw (i : Fin 3) : raw ν i = t * raw P.μ i := by
    have hft : ∀ᵐ x ∂P.μ, f x < ∞ := by
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ S
      · simp only [f, indicator_of_mem hx, ENNReal.ofReal_lt_top]
      · simp [f,hx]
    change (∫ x, feature i x ∂P.μ.withDensity f) = _
    rw [integral_withDensity_eq_integral_toReal_smul hf hft,
      ← weighted_integral P hinv i, ← integral_indicator hS]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ S
    · have hp : 0 ≤ w x := (half_pos ht).le.trans (hb x hx).1
      simp only [f, indicator_of_mem hx, ENNReal.toReal_ofReal hp, smul_eq_mul]
      exact mul_comm _ _
    · change (f x).toReal • feature i x = S.indicator _ x
      simp [f,hx]
  let Q : Portion P t := ⟨ν, ht, hupper.trans Measure.restrict_le_self, hraw⟩
  refine ⟨Q, rate n / 2, half_pos (rate_pos n), ?_, ?_⟩
  · have he : ∀ᵐ x ∂P.μ, x ∈ (root P).region := by
      filter_upwards [P.ae_box] with x hx
      exact ⟨show -(P.R+1) < x by linarith [hx.1], show x ≤ P.R+1 by linarith [hx.2]⟩
    exact he.filter_mono ((Measure.absolutelyContinuous_of_le Q.le).smul_left _).ae_le
  intro j J hJ hpos
  have hq : Q.law.μ.real J.region = t⁻¹ * ν.real J.region := by
    change (ENNReal.ofReal t⁻¹ • ν).real _ = _
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
  rw [hq] at hpos ⊢
  have htν : ν J.region ≠ ∞ := ((Q.le _).trans_lt (measure_lt_top _ _)).ne
  have hu := ENNReal.toReal_mono (measure_ne_top (P.μ.restrict S) _) (hupper J.region)
  change ν.real J.region ≤ (P.μ.restrict S).real J.region at hu
  rw [measureReal_restrict_apply J.meas, inter_comm] at hu
  have hv : 0 < ν.real J.region := pos_of_mul_pos_right hpos (inv_pos.mpr ht).le
  have hocc := occupied P.μ (rate n) hJ (hv.trans_le hu)
  have hl := ENNReal.toReal_mono htν (hlower J.region)
  change (ENNReal.ofReal (t/2) • P.μ.restrict S).real J.region ≤ ν.real J.region at hl
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (half_pos ht).le,
    measureReal_restrict_apply J.meas, inter_comm] at hl
  apply (le_inv_mul_iff₀ ht).mpr
  calc
    _ = t/2 * floorMass (rate n) j J := by unfold floorMass; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hocc (half_pos ht).le).trans hl

end Moments

/-- Moment-preserving deletion of a prescribed fraction p of a site law. -/
theorem split_law (P : Law) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ (ρ τ : Law) (I : Cell) (a : ℝ),
      P.μ = ENNReal.ofReal (1-p) • ρ.μ + ENNReal.ofReal p • τ.μ ∧
      ρ.mean = P.mean ∧ τ.mean = P.mean ∧
      ρ.variance = P.variance ∧ τ.variance = P.variance ∧ RegularTree ρ I a := by
  have ht : 1-p < 1 := by linarith
  obtain ⟨Q, a, H⟩ := component P (sub_pos.mpr hp') ht
  refine ⟨Q.law, (Q.rest ht).law, root P, a, ?_, Q.mean, (Q.rest ht).mean,
    Q.variance, (Q.rest ht).variance, H⟩
  simpa only [sub_sub_cancel] using Q.decompose ht

end Anderson
