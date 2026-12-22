module

public import General.TagRate
public import General.ScaleWindow

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale bookkeeping for the collapsed terminal metric. At stage j the
slope is 1/2 + 4⁻ʲ and the additive error is the current residual scale
to the power -1.03. This leaves enough margin for a full wave of
separated groups, each of size at most 4ʲ plus its inspection budget. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC.S78 Scales Split
variable {d m j : ℕ} {g t : ℝ}

def smallLevel : ℝ := (1/16:ℝ)^50
def slope (j : ℕ) : ℝ := 1/2 + 1/(4:ℝ)^j
def error (t : ℝ) : ℝ := t ^ (-1.03 : ℝ)
def cap (j : ℕ) (t : ℝ) : ℕ := 4^j + heatLimit t

theorem smallLevel_pos : 0 < smallLevel := by unfold smallLevel; positivity
theorem smallLevel_le_one : smallLevel ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)

theorem slope_pos (j : ℕ) : 0 < slope j := by unfold slope; positivity
theorem half_le (j : ℕ) : 1/2 ≤ slope j := le_add_of_nonneg_right (by positivity)
theorem slope_le (hj : 2 ≤ j) : slope j ≤ 98/100 := by
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4^2)
    (pow_le_pow_right₀ (by norm_num) hj)
  unfold slope
  linarith

theorem power_margin (ht : 0 < t) (h : t ≤ smallLevel) :
    16 * t ^ (-1.01 : ℝ) ≤ error t := by
  have hs : t ^ (0.02:ℝ) ≤ 1/16 := by
    refine (Real.rpow_le_rpow ht.le h (by norm_num : (0:ℝ) ≤ 0.02)).trans_eq ?_
    rw [smallLevel,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/16)]
    norm_num
  have he : t ^ (-1.01 : ℝ) = t ^ (0.02:ℝ) * error t := by
    rw [error,← Real.rpow_add ht]
    norm_num
  rw [he,← mul_assoc]
  exact mul_le_of_le_one_left (by unfold error; positivity) (by linarith)

theorem reach_le (hd : 1 ≤ d) (hg : 0 < g) (h : initial g m ≤ smallLevel) :
    (reach d g m : ℝ) ≤ error (initial g m) := by
  have ht : 0 < initial g m := (level_start g m) ▸ level_pos hg (startDepth g) m
  have h₁ := h.trans smallLevel_le_one
  have h₂ : (initial g m)^(-nu d) ≤ (initial g m)^(-1.01:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht h₁ (by linarith [(nu_range hd).2])
  have h₃ : 1 ≤ (initial g m)^(-1.01:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht h₁ (by norm_num : (-1.01:ℝ) ≤ 0)
  unfold reach
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (initial g m)^(-nu d))).le.trans ?_
  linarith [power_margin ht h]

theorem level_le_start (hg : 0 < g) (hj : startDepth g ≤ j) (m : ℕ) :
    level g j m ≤ initial g m := by
  rw [← level_start,level_formula hj,level_formula le_rfl]
  exact add_le_add_left (div_le_div_of_nonneg_left (by unfold factor; positivity)
    (by positivity) (pow_le_pow_right₀ (by norm_num) hj)) _

theorem error_double (hg : 0 < g) (hj : startDepth g ≤ j) (hm : j+1 ≤ m) :
    2 * error (level g j m) ≤ error (level g (j+1) m) := by
  have hf : 0 < factor g := by unfold factor; positivity
  have h : 2 * level g (j+1) m ≤ level g j m := by
    have hu := div_le_div_of_nonneg_left hf.le (by positivity : (0:ℝ) < 4^(j+1))
      (pow_le_pow_right₀ (by norm_num) hm)
    have he : factor g / (4:ℝ)^j = 4 * (factor g / (4:ℝ)^(j+1)) := by
      rw [pow_succ]
      field_simp
    rw [level_formula hj,level_formula (by omega : startDepth g ≤ j+1)]
    linarith [show 0 ≤ factor g / (4:ℝ)^(j+1) by positivity]
  have ht := level_pos hg (j+1) m
  have hu := Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num : (-1.03:ℝ) ≤ 0)
  rw [Real.mul_rpow (by norm_num) ht.le] at hu
  have hb : (2:ℝ)^(-1.03:ℝ) ≤ 1/2 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (-1.03:ℝ) ≤ -1)).trans_eq (by rw [Real.rpow_neg_one,one_div])
  have hh := hu.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  unfold error
  linarith

theorem cap_bound (hg : 0 < g) (hs : g ≤ 1) (hj : startDepth g ≤ j) (hm : j ≤ m)
    (h : level g j m ≤ smallLevel) : 4 * (cap j (level g j m) : ℝ) ≤ error (level g j m) := by
  have ht := level_pos hg j m
  have h₁ := h.trans smallLevel_le_one
  have hf := (factor_range hg hs).2
  have hu : level g j m ≤ 2 / (4:ℝ)^j := by
    rw [level_formula hj]
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
      (by positivity : (0:ℝ) < 4^j) (pow_le_pow_right₀ (by norm_num) hm)
    have hf' := div_le_div_of_nonneg_right hf (by positivity : (0:ℝ) ≤ 4^m)
    have hf'' := div_le_div_of_nonneg_right hf (by positivity : (0:ℝ) ≤ 4^j)
    rw [show (2:ℝ) = 1+1 by norm_num,add_div]
    linarith
  have h₂ : (4:ℝ)^j ≤ 2 * level g j m ^ (-1.01:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht h₁
      (by norm_num : (-1.01:ℝ) ≤ -1)) (by norm_num : (0:ℝ) ≤ 2))
    rw [Real.rpow_neg_one,← div_eq_mul_inv,le_div_iff₀' ht]
    exact (le_div_iff₀ (by positivity)).mp hu
  have h₃ : (heatLimit (level g j m) : ℝ) ≤ level g j m ^ (-1.01:ℝ) := by
    unfold heatLimit
    exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_ge ht h₁
      (by norm_num [heatExponent,AndersonAC.S78.delta]))
  unfold cap
  push_cast
  linarith [power_margin ht h,show (0:ℝ) ≤ level g j m ^ (-1.01:ℝ) by positivity]

theorem error_bound (hg : 0 < g) (hs : g ≤ 1) (hj : startDepth g ≤ j)
    (h : level g j m ≤ smallLevel) : error (level g j m) ≤ 16 * ((4:ℝ)^j)^2 := by
  have ht := level_pos hg j m
  have hu := level_lower hg hs hj m
  rw [one_div,inv_pow,← one_div,div_le_iff₀ (by positivity)] at hu
  have hi : (level g j m)⁻¹ ≤ 4 * (4:ℝ)^j := by
    rw [← one_div,div_le_iff₀ ht]
    linarith
  refine (Real.rpow_le_rpow_of_exponent_ge ht (h.trans smallLevel_le_one)
    (by norm_num : (-2:ℝ) ≤ -1.03)).trans ?_
  rw [Real.rpow_neg ht.le,Real.rpow_two,← inv_pow]
  exact (pow_le_pow_left₀ (by positivity) hi 2).trans_eq (by ring)

private theorem numeric_margin {q c μ M : ℝ} (hq : 16 ≤ q) (hc : 1/2 ≤ c) (hu : c ≤ 1)
    (hμ : 0 ≤ μ) (hM : 0 ≤ M) (h : μ + 2*M ≤ 16*q^2) :
    2*M < c * (q^8 - 2*q^4) - μ ∧
    c - 3/q ≤ c * (1 - 2*M / (c * (q^8 - 2*q^4) - μ)) := by
  let L := c * (q^8 - 2*q^4) - μ
  have hp : 0 < q := by linarith
  have h₂ : 16 ≤ q^2 := by nlinarith
  have h₄ : 16*q^2 ≤ q^4 := by nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg q)]
  have h₈ : 8*q^4 ≤ q^8 := by
    have hu : 8 ≤ q^4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ q^4)]
  have hL : 2*q^4 ≤ L := by
    unfold L
    linarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ q^8 - 2*q^4)]
  have hL' : 0 < L := by linarith
  have hb : 2*M/L ≤ 1/q := by
    rw [div_le_div_iff₀ hL' hp,one_mul]
    have h' : 2*M ≤ 16*q^2 := by linarith
    nlinarith only [hL,mul_le_mul_of_nonneg_right h' hp.le,
      mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ q^3),
      show 0 ≤ q^4 by positivity]
  change 2*M < L ∧ c - 3/q ≤ c * (1 - 2*M/L)
  constructor
  · linarith
  · rw [mul_sub,mul_one]
    exact sub_le_sub_left ((mul_le_of_le_one_left (by positivity) hu).trans
      (hb.trans (div_le_div_of_nonneg_right (by norm_num) hp.le))) _

/-- At each successive wave the new additive and multiplicative losses
fit the stated budgets. -/
theorem wave_budget (hg : 0 < g) (hs : g ≤ 1) (hn : 2 ≤ startDepth g)
    (hj : startDepth g ≤ j) (hm : j+1 ≤ m) (h : initial g m ≤ smallLevel) :
    let M : ℝ := cap (j+1) (level g (j+1) m)
    let L := slope j * (separationRadius (j+1) - 2 * inspectionRadius (j+1)) - error (level g j m)
    2 * M < L ∧ slope (j+1) ≤ slope j * (1 - 2*M/L) ∧
      error (level g j m) + 2*M ≤ error (level g (j+1) m) := by
  have hj' : startDepth g ≤ j+1 := by omega
  have ht := (level_le_start hg hj' m).trans h
  have hstep : error (level g j m) + 2*(cap (j+1) (level g (j+1) m) : ℝ) ≤
      error (level g (j+1) m) := by
    linarith [error_double hg hj hm,cap_bound hg hs hj' hm ht]
  have hq : 16 ≤ (4:ℝ)^(j+1) := by
    refine (by norm_num : (16:ℝ) ≤ 4^2).trans ( pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : 2 ≤ j+1))
  have hc : slope j ≤ 1 := (slope_le (hn.trans hj)).trans (by norm_num)
  have hb := numeric_margin hq (half_le j) hc
    (by unfold error; have := level_pos hg j m; positivity : 0 ≤ error (level g j m))
    (Nat.cast_nonneg _) (hstep.trans (error_bound hg hs hj' ht))
  have he : slope j - 3/(4:ℝ)^(j+1) = slope (j+1) := by
    rw [slope,slope,pow_succ]
    field_simp
    ring
  rw [he,← pow_mul,← pow_mul,Nat.mul_comm (j+1) 8,Nat.mul_comm (j+1) 4] at hb
  exact ⟨hb.1,hb.2,hstep⟩

end Anderson.Scheduling.Schedule.Replay.Metric
