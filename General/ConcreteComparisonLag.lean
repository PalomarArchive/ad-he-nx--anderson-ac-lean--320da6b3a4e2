module

public import General.ConcreteComparisonFrozen

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The diagonal error from a completed sweep is small enough for a
reset at any of the admissible next scales. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open AndersonAC Filter Topology

theorem lag_transfer {C : ℝ} (hC : 0 ≤ C) :
    ∃ t₀ > 0, ∀ {t t' : ℝ}, 0 < t → t < t₀ → t/4 ≤ t' → t' ≤ t →
      C * S45.power t S45.beta ≤ t' ^ (0.36 * S78.delta) := by
  obtain ⟨t₀,ht₀,H⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    (LogLoss.spend (C * 4 ^ S45.beta) 0 (show 0.36 * S78.delta < S45.beta by
      norm_num [S45.beta,S45.delta,S78.delta]))
  refine ⟨t₀, ht₀, ?_⟩
  intro t t' ht hs h₁ h₂
  have hp : 0 < t' := by linarith
  have h := H (show t' ∈ Set.Ioo 0 t₀ from ⟨hp,h₂.trans_lt hs⟩)
  rw [pow_zero,mul_one] at h
  refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le
    (show t ≤ 4*t' by linarith) (show 0 ≤ S45.beta by norm_num [S45.beta,S45.delta])) hC) ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hp.le,← mul_assoc]
  exact h

end Anderson.Scheduling.Recenter
