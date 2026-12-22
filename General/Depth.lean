module

public import General.Scales

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial depth, physical residual scale and height. -/
noncomputable section
namespace Anderson
open Filter Topology

def startDepth (g : ℝ) : ℕ := ⌊Real.log ((g ^ 2)⁻¹) / Real.log 4⌋₊

def height (g : ℝ) (m : ℕ) : ℝ :=
  (g ^ 2 * (4 : ℝ) ^ startDepth g) / (4 : ℝ) ^ m

def initial (g : ℝ) (m : ℕ) := g^2 + height g m

theorem depth_bracket {g : ℝ} (hg : 0 < g) (hs : g ≤ 1) :
    (4:ℝ) ^ startDepth g ≤ (g^2)⁻¹ ∧ (g^2)⁻¹ < (4:ℝ) ^ (startDepth g+1) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hlo : 0 ≤ Real.log ((g^2)⁻¹) / Real.log 4 := by
    refine div_nonneg (Real.log_nonneg ?_) hp.le
    exact one_le_inv₀ (by positivity) |>.mpr (by nlinarith)
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    exact (le_div_iff₀ hp).mp (Nat.floor_le hlo)
  · rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one]
    exact (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)

theorem depth_growth (n : ℕ) {g : ℝ} (hg : 0 < g) (h : g ≤ (4:ℝ)⁻¹ ^ n) :
    n ≤ startDepth g := by
  have hg1 : g ≤ 1 := h.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have he : (4:ℝ)^n ≤ (g^2)⁻¹ := by
    rw [inv_pow] at h
    exact (le_inv_comm₀ (by positivity) (by positivity)).mpr
      ((show g^2 ≤ g by nlinarith).trans h)
  by_contra! hlt
  have h₁ := (depth_bracket hg hg1).2
  exact h₁.not_ge ((pow_le_pow_right₀ (by norm_num) hlt).trans he)

theorem depth_tendsto : Tendsto startDepth (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ) < (4:ℝ)⁻¹ ^ n by positivity)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with g hg h
  exact depth_growth n hg (le_of_lt h)

theorem height_eq {g : ℝ} {m : ℕ} (hm : startDepth g ≤ m) :
    height g m = Scales.residual g (m - startDepth g) := by
  rw [height, Scales.residual,one_div, inv_pow, pow_sub₀ _ (by norm_num) hm]
  field_simp

theorem initial_bracket {g : ℝ} (hg : 0 < g) (hs : g ≤ 1)
    {m : ℕ} (hm : startDepth g ≤ m) :
    0 < initial g m ∧ (4:ℝ) ^ startDepth g / 2 ≤ (initial g m)⁻¹ ∧
      (initial g m)⁻¹ < (4:ℝ) ^ (startDepth g+1) := by
  obtain ⟨hl,hu⟩ := depth_bracket hg hs
  have hh : 0 < height g m := by unfold height; positivity
  have hh' : height g m ≤ g^2 := by
    rw [height_eq hm,Scales.residual]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have ht : 0 < initial g m := add_pos (by positivity) hh
  refine ⟨ht,?_,(inv_anti₀ (show 0 < g^2 by positivity)
    (show g^2 ≤ initial g m from le_add_of_nonneg_right hh.le)).trans_lt hu⟩
  · have hl' : (4:ℝ) ^ startDepth g * g^2 ≤ 1 := by
      exact (le_div_iff₀ (by positivity : 0 < g^2)).mp (by rwa [one_div])
    rw [← one_div, le_div_iff₀ ht,div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    unfold initial
    nlinarith [mul_le_mul_of_nonneg_left hh' (show (0:ℝ) ≤ (4:ℝ)^startDepth g by positivity)]

end Anderson
