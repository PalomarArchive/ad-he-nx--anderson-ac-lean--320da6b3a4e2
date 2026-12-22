module

public import General.LogLoss
public import AndersonAC.S45.OneTrialProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Absorb the exact cost of the ordered martingale conversion.
The estimate applies for every fixed logarithmic loss exponent. -/
noncomputable section
namespace Anderson.LogLoss
open AndersonAC.S45 AndersonAC.AgentS45 Filter Topology Set

def trialCost (d : ℕ) (B : ℝ) := 2 * B * (1 + Real.log B + 6 * (d : ℝ))

theorem trialCost_lower {B : ℝ} (hB : 1 ≤ B) (d : ℕ) : 1 ≤ trialCost d B := by
  have hf : 1 ≤ 1 + Real.log B + 6 * (d : ℝ) :=
    (le_add_of_nonneg_right (Real.log_nonneg hB)).trans (le_add_of_nonneg_right (by positivity))
  exact one_le_mul_of_one_le_of_one_le (by linarith) hf

theorem trialCost_upper {B : ℝ} (hB : 1 ≤ B) (d : ℕ) :
    trialCost d B ≤ (2 * (1 + 6 * (d : ℝ))) * B^2 := by
  have hb : 0 < B := one_pos.trans_le hB
  have h := Real.log_le_sub_one_of_pos hb
  have hf : 1 + Real.log B + 6 * (d : ℝ) ≤ (1 + 6 * (d : ℝ)) * B := by
    nlinarith [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) d)]
  exact (mul_le_mul_of_nonneg_left hf (show 0 ≤ 2 * B by positivity)).trans_eq (by ring)

theorem eventual_cost (d k : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    1 ≤ C * logFactor t ^ k ∧
    6 * trialCost d (C * logFactor t ^ k) * Aconst ^ 3 * power t eta ≤ 1 := by
  let L := 6 * (2 * (1 + 6 * (d : ℝ))) * C^2 * Aconst^3
  filter_upwards [self_mem_nhdsWithin,bound_eventually,
    (absorb L (k*2) eta_pos).eventually (ge_mem_nhds one_pos)] with t ht hb hs
  have hh := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n := k) hb.1)
  have he := trialCost_upper hh d
  have hA := one_le_Aconst
  have ht0 : 0 ≤ power t eta := Real.rpow_nonneg (le_of_lt ht) _
  refine ⟨hh,le_trans ?_ hs⟩
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6))
      (show 0 ≤ Aconst^3 by positivity)) ht0
  refine hu.trans_eq ?_
  change _ = L * logFactor t ^ (k*2) * t ^ eta
  rw [pow_mul]
  rw [power_def]
  unfold L
  ring

end Anderson.LogLoss
