module

public import AndersonAC.MathImports

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Modified to import only the Mathlib modules needed here.

/-! Exact scale arithmetic for Sections 3–5. Here k counts steps from n₀. -/
noncomputable section
namespace Anderson.Scales
open Filter Topology

def residual (g : ℝ) (k : ℕ) := g ^ 2 * (1 / 4 : ℝ) ^ k

theorem residual_pos {g : ℝ} (hg : 0 < g) (k : ℕ) : 0 < residual g k := by
  unfold residual
  positivity

theorem residual_succ (g : ℝ) (k : ℕ) :
    residual g (k + 1) = residual g k / 4 := by
  unfold residual
  rw [pow_succ]
  ring

theorem residual_antitone (g : ℝ) : Antitone (residual g) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [residual_succ]
  have h : 0 ≤ residual g k := by unfold residual; positivity
  linarith

theorem residual_tendsto (g : ℝ) : Tendsto (residual g) atTop (𝓝 0) := by
  unfold residual
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (g ^ 2)

def ratio (s η : ℝ) := (s / 4 + η) / (s + η)

theorem ratio_bounds {s η : ℝ} (hs : 0 < s) (hη : 0 ≤ η) (hle : η ≤ s) :
    1 / 4 ≤ ratio s η ∧ ratio s η ≤ 5 / 8 := by
  have ht := add_pos_of_pos_of_nonneg hs hη
  exact ⟨(le_div_iff₀ ht).mpr (by linarith), (div_le_iff₀ ht).mpr (by linarith)⟩

theorem ordinary_variance {s η : ℝ} (hs : 0 < s) (hη : 0 ≤ η) (hle : η ≤ s) :
    0 < 1 - ratio s η ∧ (3 * s / 4) / (1 - ratio s η) = s + η := by
  have hw : 0 < 1 - ratio s η := by linarith [(ratio_bounds hs hη hle).2]
  refine ⟨hw, (div_eq_iff hw.ne').mpr ?_⟩
  have ht := add_pos_of_pos_of_nonneg hs hη
  unfold ratio
  field_simp
  ring

theorem at_stage {g : ℝ} (hg : 0 < g) {k m : ℕ} (hkm : k ≤ m) :
    let s := residual g k
    let η := residual g m
    let θ := (residual g (k+1) + η) / (s + η)
    1 / 4 ≤ θ ∧ θ ≤ 5 / 8 ∧ (3 * s / 4) / (1 - θ) = s + η := by
  dsimp only
  rw [residual_succ]
  have hs := residual_pos hg k
  have hη := (residual_pos hg m).le
  have hle := residual_antitone g hkm
  exact ⟨(ratio_bounds hs hη hle).1, (ratio_bounds hs hη hle).2,
    (ordinary_variance hs hη hle).2⟩

theorem last_sweep (η : ℝ) : (Real.sqrt 2) ^ 2 * η = η + η := by
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- All three margins in units of δ. For the second moment one spends twice
the budget exponent. The jump and mean each cost it once. -/
structure Budget where
  mean : ℚ
  variance : ℚ
  jump : ℚ
  test : ℚ

def lag : Budget := ⟨1/2, 1, 1/2, 44/100⟩
def matrix : Budget := ⟨42/100, 1/2, 1/4, 125/1000⟩
def row : Budget := ⟨5/1000, 5/1000, 25/10000, 5/10000⟩

def gains (b : Budget) : ℚ × ℚ × ℚ :=
  (b.mean - b.test, b.variance - 2*b.test, b.jump - b.test)

theorem gains_table :
    gains lag = (6/100, 12/100, 6/100) ∧
    gains matrix = (295/1000, 25/100, 125/1000) ∧
    gains row = (45/10000, 4/1000, 2/1000) := by
  norm_num [gains, lag, matrix, row]

theorem margin (b : Budget) (hb : b = lag ∨ b = matrix ∨ b = row) :
    2/1000 ≤ (gains b).1 ∧ 2/1000 ≤ (gains b).2.1 ∧ 2/1000 ≤ (gains b).2.2 := by
  rcases hb with rfl | rfl | rfl <;> norm_num [gains, lag, matrix, row]

/-- Every fixed logarithmic loss is absorbed by any positive power. -/
theorem absorb_log (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => |Real.log t| ^ k * t ^ a) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ) (neg_lt_zero.mpr ha)
    ).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [Real.rpow_natCast, Real.rpow_neg ht.le, div_inv_eq_mul]

end Anderson.Scales
