module

public import General.LogGamma
public import General.ScaleWindow

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A single weak-coupling interval works simultaneously at all levels,
including the preliminary and final sweeps. -/
noncomputable section
namespace Anderson.Sharp
open MeasureTheory Scales LogLoss AndersonAC.S45 Filter Topology Set

def Admissible (C t : ℝ) : Prop :=
  0 < t ∧ t ≤ 1 ∧ C ≤ scaleBound C t ∧ Real.sqrt t * scaleBound C t < (4*C^2)⁻¹

theorem admissible_small {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Admissible C t := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),
    bound_eventually,(absorb C 2 (show (0:ℝ) < 1/2 by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < (4*C^2)⁻¹ by positivity))] with t ht ht' hb hs
  refine ⟨ht,le_of_lt ht',le_mul_of_one_le_right hc.le (one_le_pow₀ hb.1),?_⟩
  rw [mul_comm,Real.sqrt_eq_rpow]
  exact hs

theorem uniformly_small {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ g, 0 < g → g < t₀ →
    g ≤ 1/2 ∧ ∀ j m : ℕ, startDepth g ≤ m → Admissible C (level g j m) := by
  obtain ⟨δ,hδ,ha⟩ := Metric.mem_nhdsWithin_iff.mp
    (show {t | Admissible C t} ∈ 𝓝[>] (0:ℝ) from admissible_small hC)
  refine ⟨min (1/2) δ,lt_min (by norm_num) hδ,?_⟩
  intro g hg hgt
  obtain ⟨hs,hgδ⟩ := lt_min_iff.mp hgt
  refine ⟨hs.le,fun j m hm => ha ⟨?_,level_pos hg _ _⟩⟩
  rw [Metric.mem_ball, Real.dist_eq,sub_zero, abs_of_pos (level_pos hg _ _)]
  have he (k : ℕ) : residual g k ≤ g^2 := by
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [level,height_eq hm]
  exact (add_le_add (he _) (he _)).trans_lt (by nlinarith)

theorem loss_le {C K t : ℝ} (h : 2*K ≤ C) :
    Split.loss K t ≤ scaleBound C t := by
  unfold Split.loss scaleBound logFactor
  rw [one_div]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem Admissible.den {C L t : ℝ} (h : Admissible C t) (hL : L ≤ scaleBound C t) :
    Real.sqrt t * L < (4*C^2)⁻¹ :=
  (mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg _)).trans_lt h.2.2.2

end Anderson.Sharp
