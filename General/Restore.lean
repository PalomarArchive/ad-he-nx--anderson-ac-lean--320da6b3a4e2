module

public import General.Moments
public import General.Pruning

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Restore the first three raw moments after pruning, by a small quadratic
change of density on the surviving set. -/
noncomputable section
namespace Anderson.Moments
open Pruning MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

variable (P : Law)

def root : Cell := ⟨-(P.R + 1), P.R + 1, by linarith [P.Rpos]⟩

theorem root_full : P.μ.real (root P).region = 1 := by
  have he : ∀ᵐ x ∂P.μ, x ∈ (root P).region := by
    filter_upwards [P.ae_box] with x hx
    exact ⟨show -(P.R+1) < x by linarith [hx.1], show x ≤ P.R+1 by linarith [hx.2]⟩
  rw [← measureReal_restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem he, probReal_univ]

def rate (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

def kept (n : ℕ) := core P.μ (rate n) 0 (root P)
def surviving (n : ℕ) := P.μ.restrict (kept P n)

theorem kept_meas (n : ℕ) : MeasurableSet (kept P n) := core_meas _ _ _ _

theorem lost_tendsto : Tendsto (fun n => P.μ.real (kept P n)ᶜ) atTop (𝓝 0) := by
  have hr : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun n => 2 * rate n * (root P).width) atTop (𝓝 0) := by
    simpa using (hr.const_mul 2).mul_const (root P).width
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => measureReal_nonneg) fun n => ?_
  rw [measureReal_compl (kept_meas P n), probReal_univ, ← root_full P]
  exact core_cost P.μ _ (rate_pos n).le (root P)

theorem kept_integral {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x, f x ∂surviving P n) atTop (𝓝 (∫ x, f x ∂P.μ)) := by
  obtain ⟨B,hB⟩ := P.continuous_bound hf
  have hu : Tendsto (fun n => B * P.μ.real (kept P n)ᶜ) atTop (𝓝 0) := by
    simpa using (lost_tendsto P).const_mul B
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => norm_nonneg _) fun n => ?_
  unfold surviving
  rw [← integral_add_compl (kept_meas P n) (P.continuous_int hf), sub_add_cancel_left, norm_neg]
  exact norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) (ae_restrict_of_ae hB)

theorem gram_limit : Tendsto (fun n => gram (surviving P n)) atTop (𝓝 (gram P.μ)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  exact kept_integral P ((feature_cont i).mul (feature_cont j))

theorem raw_limit : Tendsto (fun n => raw (surviving P n)) atTop (𝓝 (raw P.μ)) :=
  tendsto_pi_nhds.mpr fun i => kept_integral P (feature_cont i)

theorem gram_eventually : ∀ᶠ n in atTop, IsUnit (gram (surviving P n)).det := by
  have h := continuous_id.matrix_det.continuousAt.tendsto.comp (gram_limit P)
  have he : (gram P.μ).det ≠ 0 := (gram_unit P).ne_zero
  exact (h.eventually (isOpen_ne.mem_nhds he)).mono fun _ hn => isUnit_iff_ne_zero.mpr hn

theorem inverse_limit :
    Tendsto (fun n => (gram (surviving P n))⁻¹) atTop (𝓝 (gram P.μ)⁻¹) := by
  have h : ContinuousAt Ring.inverse (gram P.μ).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (gram_unit P).ne_zero
  exact (continuousAt_matrix_inv _ h).tendsto.comp (gram_limit P)

def gap (t : ℝ) (n : ℕ) : V := t • (raw P.μ - raw (surviving P n))

def coefficients (t : ℝ) (n : ℕ) : V := (gram (surviving P n))⁻¹ *ᵥ gap P t n

theorem coeff_limit (t : ℝ) : Tendsto (coefficients P t) atTop (𝓝 0) := by
  have hg : Tendsto (gap P t) atTop (𝓝 0) := by
    unfold gap
    simpa [gap] using (tendsto_const_nhds (x := t)).smul ((raw_limit P).const_sub (raw P.μ))
  have hc : Continuous (fun p : Mat × V => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  unfold coefficients
  simpa only [coefficients, Function.comp_def, mulVec_zero] using
    hc.continuousAt.tendsto.comp ((inverse_limit P).prodMk_nhds hg)

theorem weighted_integral {t : ℝ} {n : ℕ} (h : IsUnit (gram (surviving P n)).det) (i : Fin 3) :
    (∫ x in kept P n, feature i x * (t + quad (coefficients P t n) x) ∂P.μ) =
      t * raw P.μ i := by
  have hsolve : gram (surviving P n) *ᵥ coefficients P t n = gap P t n := by
    rw [coefficients, mulVec_mulVec, Matrix.mul_nonsing_inv _ h, one_mulVec]
  simp_rw [mul_add]
  rw [integral_add, integral_mul_const, ← gram_mul]
  · change raw (surviving P n) i * t + (gram (surviving P n) *ᵥ coefficients P t n) i = _
    rw [hsolve, gap, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · exact (P.continuous_int ((feature_cont i).mul continuous_const)).restrict
  · exact (P.continuous_int ((feature_cont i).mul (quad_cont _))).restrict

def envelope (R : ℝ) (b : V) := |b 0| + |b 1| * R + |b 2| * R ^ 2

theorem quad_bound {R x : ℝ} (hx : |x| ≤ R) (b : V) : |quad b x| ≤ envelope R b := by
  have h1 : |b 1*x| ≤ |b 1| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h2 : |b 2*x^2| ≤ |b 2| * R^2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
  rw [expand]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add le_rfl h1)) h2)

theorem weight_bounds (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    ∀ᶠ n in atTop, ∀ x ∈ kept P n, t/2 ≤ t + quad (coefficients P t n) x ∧
      t + quad (coefficients P t n) x ≤ 1 := by
  have hc : Continuous (envelope (P.R + 1)) := by unfold envelope; fun_prop
  have hs : Tendsto (fun n => envelope (P.R+1) (coefficients P t n)) atTop (𝓝 0) := by
    have hu := hc.continuousAt.tendsto.comp (coeff_limit P t)
    simpa [Function.comp_def, envelope] using hu
  filter_upwards [hs.eventually (gt_mem_nhds (lt_min (half_pos ht) (sub_pos.mpr ht')))]
    with n hn
  intro x hx
  have hb : |x| ≤ P.R+1 := by
    have hy := core_sub P.μ (rate n) 0 (root P) hx
    exact abs_le.mpr ⟨hy.1.le, hy.2⟩
  have hq := abs_le.mp (quad_bound hb (coefficients P t n))
  have he : envelope (P.R+1) (coefficients P t n) < min (t/2) (1-t) := hn
  exact ⟨by linarith [lt_min_iff.mp he |>.1, hq.1], by linarith [lt_min_iff.mp he |>.2, hq.2]⟩

end Anderson.Moments
