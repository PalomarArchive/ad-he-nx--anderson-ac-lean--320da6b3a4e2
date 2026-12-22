module

public import General.TileSize
public import General.Depth
public import AndersonAC.S78Moment.Geometry

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale-uniform control of the preliminary tag tests. No estimate for
the numerical stopping rule is included in the tag probability. -/
noncomputable section
namespace Anderson.Split
open Filter Topology AndersonAC.S78

def reach (d : ℕ) (g : ℝ) (m : ℕ) := ⌈(initial g m) ^ (-nu d)⌉₊
def tagExponent (d : ℕ) := nu d / 4
def tagBase (d : ℕ) := (4:ℝ) ^ tagExponent d

theorem nu_range {d : ℕ} (hd : 1 ≤ d) : 0 < nu d ∧ nu d ≤ 1 := by
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by linarith
  unfold nu AndersonAC.S78.delta
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith

theorem tagBase_large {d : ℕ} (hd : 1 ≤ d) : 1 < tagBase d :=
  Real.one_lt_rpow (by norm_num) (div_pos (nu_range hd).1 (by norm_num))

theorem reach_lower {d m : ℕ} (hd : 1 ≤ d) {g : ℝ} (hg : 0 < g) (hs : g ≤ 1)
    (hn : 2 ≤ startDepth g) (hm : startDepth g ≤ m) :
    (tagBase d ^ startDepth g)^2 ≤ (reach d g m : ℝ) := by
  obtain ⟨ht,hl,_⟩ := initial_bracket hg hs hm
  let n := startDepth g
  have hn' : 2 ≤ n := hn
  have hl' : 4^(n-1) ≤ (initial g m)⁻¹ := by
    refine le_trans ?_ hl
    have e : (4:ℝ)^n = 4^(n-1)*4 := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega),pow_succ]
    change (4:ℝ)^(n-1) ≤ 4^n / 2
    rw [e]
    linarith [show (0:ℝ) ≤ 4^(n-1) by positivity]
  refine le_trans ?_ (Nat.le_ceil ((initial g m)^(-nu d)))
  rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hl' (nu_range hd).1.le)
  unfold tagBase tagExponent
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_natCast_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
  have hk : (2:ℝ) ≤ n := by exact_mod_cast hn'
  change nu d / 4 * (n:ℝ) * ((2:ℕ):ℝ) ≤ _
  push_cast
  nlinarith [(nu_range hd).1]

theorem reach_upper {d m : ℕ} (hd : 1 ≤ d) {g : ℝ} (hg : 0 < g) (hs : g ≤ 1)
    (hn : 2 ≤ startDepth g) (hm : startDepth g ≤ m) :
    2 * reach d g m < 4^(6 * startDepth g) := by
  obtain ⟨ht,_,hu⟩ := initial_bracket hg hs hm
  let n := startDepth g
  have hn' : 2 ≤ n := hn
  have h₁ : (initial g m)^(-nu d) ≤ (4:ℝ)^(n+1) := by
    rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
    refine (Real.rpow_le_rpow (by positivity) hu.le (nu_range hd).1.le).trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ 4^(n+1) from one_le_pow₀ (by norm_num)) (nu_range hd).2
    simpa only [Real.rpow_one] using h
  have h₂ : reach d g m ≤ 4^(n+1) := Nat.ceil_le.mpr (by exact_mod_cast h₁)
  have h₃ : 4^(n+1+1) ≤ (4:ℕ)^(6*n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h₃
  have : 0 < (4:ℕ)^(n+1) := by positivity
  change _ < 4^(6*n)
  omega

theorem eventually_linear {b : ℝ} (hb : 1 < b) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * (n:ℝ) ≤ b^n := by
  have hb' : 0 < b := by linarith
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (inv_nonneg.mpr hb'.le) (inv_lt_one_of_one_lt₀ hb)).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have h' : A * ((n:ℝ)^1 * (b⁻¹)^n) < 1 := hn
  rw [pow_one,inv_pow, ← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul] at h'
  exact h'.le

theorem eventually_exponent {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, (tagBase d ^ n)^2 ≤ (R:ℝ) →
      Real.log 5 + 2 * ((6*n*d:ℕ):ℝ) * Real.log 4 + tagBase d ^ n ≤
      (R:ℝ) * Real.log 2 := by
  have hb := tagBase_large hd
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_linear hb (Real.log 5 + 12 * (d:ℝ) * Real.log 4),
    (tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_ge_atTop (4:ℝ))]
    with n hn h₁ h₂
  intro R hR
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₃ : Real.log 5 + 2 * ((6*n*d:ℕ):ℝ) * Real.log 4 ≤ tagBase d ^ n := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hn' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5))]
  have h₄ : 4 ≤ tagBase d ^ n := h₂
  have h₅ : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg R : (0:ℝ) ≤ R)]

end Anderson.Split
