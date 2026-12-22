module

public import General.LogLoss
public import AndersonAC.S78.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Smallness requirements for the first diagonal reset after deletion.
All are uniform in the volume and the active set. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open AndersonAC AndersonAC.S45 Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

structure Small (A B t : ℝ) : Prop where
  positive : 0 < t
  logarithm : logFactor t ≤ 2 * Real.log (1 / t)
  lag : 10 * A^3 * power t beta ≤ t ^ (0.36 * S78.delta)
  norm : t ^ (0.36 * S78.delta) ≤ 1
  increment : power t (S45.delta / 10) ≤ 1 / 10
  radius : t ^ (0.35 * S78.delta) ≤ 1
  variation : B * t ^ (0.35 * S78.delta) ≤ 1 / 10
  rows : B * t ^ (0.10 * S78.delta) ≤ 1 / 20

theorem small (A B : ℝ) :
    ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t < t₀ → Small A B t := by
  have hh (C : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ a ≤ b := by
    simpa only [pow_zero, mul_one] using (LogLoss.absorb C 0 ha).eventually (ge_mem_nhds hb)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, Small A B t := by
    filter_upwards [self_mem_nhdsWithin,
      Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1 : ℝ)),
      LogLoss.spend (10 * A^3) 0 (show 0.36 * S78.delta < beta by
        norm_num [beta, S78.delta, S45.delta]),
      hh 1 (show 0 < 0.36 * S78.delta by norm_num [S78.delta]) zero_lt_one,
      hh 1 (show 0 < S45.delta / 10 by norm_num [S45.delta]) (show (0:ℝ) < 1 / 10 by norm_num),
      hh 1 (show 0 < 0.35 * S78.delta by norm_num [S78.delta]) zero_lt_one,
      hh B (show 0 < 0.35 * S78.delta by norm_num [S78.delta]) (show (0:ℝ) < 1 / 10 by norm_num),
      hh B (show 0 < 0.10 * S78.delta by norm_num [S78.delta]) (show (0:ℝ) < 1 / 20 by norm_num)]
      with t ht hl h₁ h₂ h₃ h₄ h₅ h₆
    refine ⟨ht, ?_, ?_, ?_, ?_, ?_, h₅, h₆⟩
    · change Real.log t ≤ -1 at hl
      rw [logFactor, one_div, Real.log_inv]
      linarith
    · rw [pow_zero, mul_one] at h₁
      exact h₁
    · simpa only [one_mul] using h₂
    · rw [one_mul] at h₃
      exact h₃
    · simpa only [one_mul] using h₄
  obtain ⟨u, hu, h⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp he
  exact ⟨u, hu, fun t ht ht' => h (show t ∈ Set.Ioo 0 u from ⟨ht, ht'⟩)⟩

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem row_operator {M : CMat I} {A B t : ℝ} (hA : 1 ≤ A)
    (ht : Small A B t) (hrow : rowNorm M ≤ 4 * A * logFactor t) (v : I → ℂ) :
    ‖M *ᵥ v‖ ≤ 8 * A * Real.log (1 / t) * ‖v‖ := by
  have hf : 0 ≤ A := zero_le_one.trans hA
  have hb : rowNorm M ≤ 8 * A * Real.log (1 / t) := hrow.trans (by
    linarith only [mul_le_mul_of_nonneg_left ht.logarithm hf])
  have hn := (norm_nonneg _).trans hb
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hn (norm_nonneg _))).mpr fun i => ?_
  have hi : l1 (M i) ≤ rowNorm M :=
    (Real.le_norm_self _).trans (norm_le_pi_norm (fun j => l1 (M j)) i)
  calc
    _ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖M i j‖ * ‖v‖ := by
      exact Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = l1 (M i) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hi.trans hb) (norm_nonneg _)

theorem norm_eq (M : CMat I) : S78.matrixNorm M = ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  unfold S78.matrixNorm
  congr 1

end Anderson.Scheduling.Recenter

