module

public import General.Depth

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale comparisons for the deletion and clearing sweeps. -/
noncomputable section
namespace Anderson.Scales

def level (g : ℝ) (j m : ℕ) := residual g (j-startDepth g) + height g m
def factor (g : ℝ) := g^2 * (4:ℝ)^startDepth g

theorem factor_range {g : ℝ} (hg : 0 < g) (hs : g ≤ 1) : 1/4 < factor g ∧ factor g ≤ 1 := by
  obtain ⟨hl,hu⟩ := depth_bracket hg hs
  rw [← one_div,le_div_iff₀' (by positivity)] at hl
  constructor
  · rw [← one_div,div_lt_iff₀' (by positivity),pow_succ (4:ℝ)] at hu
    unfold factor
    linarith
  · exact hl

theorem residual_level {g : ℝ} {j : ℕ} (hj : startDepth g ≤ j) :
    residual g (j-startDepth g) = factor g / (4:ℝ)^j := (height_eq hj).symm

theorem level_formula {g : ℝ} {j : ℕ} (hj : startDepth g ≤ j) (m : ℕ) :
    level g j m = factor g / (4:ℝ)^j + factor g / (4:ℝ)^m := by
  rw [level,residual_level hj]
  rfl

theorem level_pos {g : ℝ} (hg : 0 < g) (j m : ℕ) : 0 < level g j m :=
  add_pos (residual_pos hg _) (by unfold height; positivity)

theorem level_start (g : ℝ) (m : ℕ) : level g (startDepth g) m = initial g m := by
  simp [level,residual,initial]

theorem small_ratio {g : ℝ} (hg : 0 < g) {j m : ℕ} (hj : startDepth g ≤ j)
    (hm : j ≤ m) : height g m / level g j m ≤ (1/4:ℝ)^(m-j) := by
  have hf : 0 < factor g := by unfold factor; positivity
  have ht := level_pos hg j m
  rw [div_le_iff₀ ht,level_formula hj,one_div,inv_pow,pow_sub₀ _ (by norm_num) hm]
  change factor g / (4:ℝ)^m ≤ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (show (0:ℝ) ≤ factor g / (4:ℝ)^m by positivity))
    (show (0:ℝ) ≤ ((4:ℝ)^m / (4:ℝ)^j)⁻¹ by positivity))
  field_simp

theorem level_lower {g : ℝ} (hg : 0 < g) (hs : g ≤ 1) {j : ℕ} (hj : startDepth g ≤ j)
    (m : ℕ) : (1/4:ℝ)^j ≤ 4*level g j m := by
  rw [level_formula hj,one_div,inv_pow,← one_div]
  have hf := (factor_range hg hs).1
  have hf' : 0 < factor g := by linarith
  have h : 1 / (4:ℝ)^j ≤ 4 * (factor g / (4:ℝ)^j) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))

theorem clearing_ratio {g : ℝ} (hg : 0 < g) (hs : g ≤ 1) {j m : ℕ} (hj : startDepth g ≤ j)
    (hm : 2*j ≤ m) : height g m / level g j m ≤ 4 * level g j m :=
  (small_ratio hg hj (show j ≤ m by omega)).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (show j ≤ m-j by omega)).trans
      (level_lower hg hs hj m))

theorem initial_ratio {g : ℝ} (hg : 0 < g) (hs : g ≤ 1) {m : ℕ} (hm : 4*startDepth g ≤ m) :
    height g m / initial g m ≤ 64 * initial g m ^ 3 := by
  rw [← level_start]
  have hh := small_ratio hg (le_refl (startDepth g)) (show startDepth g ≤ m by omega)
  refine hh.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (show startDepth g * 3 ≤ m-startDepth g by omega)).trans ?_)
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (level_lower hg hs le_rfl m) 3).trans_eq (by ring)

end Anderson.Scales
