module

public import General.Scales
public import AndersonAC.S45.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale-dependent polynomial factors in the update estimates.
All statements are uniform over matrix size, site and history. -/
noncomputable section
namespace Anderson.LogLoss
open AndersonAC.S45 Filter Topology

theorem at_small {t : ℝ} (ht : 0 < t) (hs : t ≤ 1) :
    1 ≤ logFactor t ∧ logFactor t ≤ 1 + |Real.log t| := by
  rw [logFactor,one_div,Real.log_inv,abs_of_nonpos (Real.log_nonpos ht.le hs)]
  constructor <;> linarith [Real.log_nonpos ht.le hs]

theorem bound_eventually : ∀ᶠ t : ℝ in 𝓝[>] 0,
    1 ≤ logFactor t ∧ logFactor t ≤ 2 * |Real.log t| := by
  filter_upwards [self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-1 : ℝ))] with t ht hlog
  change Real.log t ≤ -1 at hlog
  rw [logFactor,one_div,Real.log_inv,abs_of_nonpos (by linarith : Real.log t ≤ 0)]
  constructor <;> linarith

theorem absorb (C : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => C * logFactor t ^ k * t ^ a) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun t : ℝ => logFactor t ^ k * t ^ a) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t : ℝ => 2^k * (|Real.log t|^k * t ^ a)) (𝓝[>] 0) (𝓝 0)
        from by simpa only [mul_zero] using (Scales.absorb_log k ha).const_mul ((2:ℝ)^k)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,bound_eventually] with t ht hb
      exact mul_nonneg (pow_nonneg (zero_le_one.trans hb.1) _) (Real.rpow_nonneg (le_of_lt ht) _)
    · filter_upwards [self_mem_nhdsWithin,bound_eventually] with t ht hb
      rw [← mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hb.1) hb.2 _)
        (Real.rpow_nonneg (le_of_lt ht) _)
  simpa only [mul_assoc,mul_zero] using hh.const_mul C

theorem spend (C : ℝ) (k : ℕ) {a b : ℝ} (hab : b < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, C * logFactor t ^ k * t ^ a ≤ t ^ b := by
  filter_upwards [self_mem_nhdsWithin,
    (absorb C k (sub_pos.mpr hab)).eventually (gt_mem_nhds zero_lt_one)] with t ht h
  change 0 < t at ht
  change C * logFactor t ^ k * t ^ (a-b) < 1 at h
  rw [Real.rpow_sub ht,← mul_div_assoc, div_lt_iff₀ (Real.rpow_pos_of_pos ht b),one_mul] at h
  exact h.le

theorem small_sqrt (C : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t * (4 * (C * logFactor t ^ 2)^2) < 1 := by
  filter_upwards [(absorb (4*C^2) 4 (by norm_num : (0:ℝ) < 1/2)).eventually
    (gt_mem_nhds zero_lt_one)] with t h
  change 4*C^2 * logFactor t ^ 4 * t ^ ((1:ℝ)/2) < 1 at h
  rw [← Real.sqrt_eq_rpow] at h
  convert h using 1
  ring

theorem moment_threshold {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ C * logFactor t ^ 2 ∧
      t < (4 * (C * logFactor t ^ 2)^2)⁻¹ ^ 2 := by
  filter_upwards [self_mem_nhdsWithin,bound_eventually,small_sqrt C] with t ht hb hh
  change 0 < t at ht
  have h₁ := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n := 2) hb.1)
  have hc : 0 < C * logFactor t ^ 2 := zero_lt_one.trans_le h₁
  refine ⟨h₁,?_⟩
  have h₂ : Real.sqrt t < (4 * (C * logFactor t ^ 2)^2)⁻¹ := by
    rw [← one_div,lt_div_iff₀ (by positivity)]
    exact hh
  exact (Real.sq_sqrt ht.le).symm.trans_lt (pow_lt_pow_left₀ h₂ (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0))

end Anderson.LogLoss
