module

public import General.ScaleWindow
public import AndersonAC.S78.Definitions
public import AndersonAC.S45.OneTrialProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Express a scale-tail estimate at the birth index, allowing the
preliminary trial or a shift by one. -/
noncomputable section
namespace Anderson.Scales
open AndersonAC.S45 AndersonAC.S78 AndersonAC.AgentS45

theorem level_upper {g : ℝ} (hg : 0 < g) (hs : g ≤ 1) {j m : ℕ}
    (hj : startDepth g ≤ j) (hm : j ≤ m) :
    level g j m ≤ 2 / (4:ℝ)^j := by
  rw [level_formula hj]
  have h := (factor_range hg hs).2
  have he : (4:ℝ)^j ≤ (4:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm
  calc
    _ ≤ 1 / (4:ℝ)^j + 1 / (4:ℝ)^m :=
      add_le_add (div_le_div_of_nonneg_right h (by positivity))
        (div_le_div_of_nonneg_right h (by positivity))
    _ ≤ 1 / (4:ℝ)^j + 1 / (4:ℝ)^j :=
      add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) he)
    _ = _ := by ring

theorem trial_rate {t c : ℝ} {j n : ℕ} (ht : 0 < t)
    (hu : t ≤ 2 / (4:ℝ)^j) (hj : 2 ≤ j) (hn : n ≤ j + 1)
    (hc : 4 * c ≤ eta) :
    Real.exp (-power t (-eta)) ≤ birthBound c n := by
  have hep := eta_pos
  have he : (4:ℝ)^(j-1) ≤ t⁻¹ := by
    rw [← one_div,le_div_iff₀ ht]
    have heq : (4:ℝ)^j = 4^(j-1) * 4 := by
      conv_lhs => rw [show j = (j-1)+1 by omega, pow_succ]
    have hz := (le_div_iff₀ (by positivity : 0 < (4:ℝ)^j)).mp hu
    rw [heq] at hz
    linarith
  have hnj : (n:ℝ) ≤ 4 * ((j-1:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 4 * (j-1) by omega)
  have hc' : c * (n:ℝ) ≤ ((j-1:ℕ):ℝ) * eta := by
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right hnj hep.le]
  rw [birthBound,power_def]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hc').trans ?_
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4),Real.rpow_natCast,
      Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
  exact Real.rpow_le_rpow (by positivity) he hep.le

theorem small_levels {t₀ : ℝ} (ht : 0 < t₀) {g : ℝ} (hg : 0 < g)
    (hs : g < min (1/2) t₀) {j m : ℕ} (hm : startDepth g ≤ m) :
    level g j m < t₀ := by
  have he (k : ℕ) : residual g k ≤ g^2 :=
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [level,height_eq hm]
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hs
  exact (add_le_add (he _) (he _)).trans_lt (by nlinarith)

end Anderson.Scales
