module

public import General.ScaledInput

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The logarithmic loss from the diameter of a posterior cell at scale t. -/
noncomputable section
namespace Anderson.Realization
open Seeds Scales

variable {ρ : Law} {C : ℝ} (W : Realization ρ C)
variable {g η : ℝ} {k : ℕ}

theorem depth_le_log (hg : 0 < g) (hs : g ≤ 1/2) (hη : 0 ≤ η)
    (hle : η ≤ residual g k) :
    (k : ℝ) ≤ Real.log (residual g k + η)⁻¹ := by
  have ht := add_pos_of_pos_of_nonneg (residual_pos hg k) hη
  have ht' : residual g k + η ≤ (1/4:ℝ)^k := by
    refine (show residual g k + η ≤ 2 * residual g k by linarith).trans ?_
    unfold Scales.residual
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by nlinarith)
  have hlo : (1:ℝ) ≤ Real.log 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  have h := Real.log_le_log ht ht'
  rw [Real.log_pow, one_div, Real.log_inv] at h
  rw [Real.log_inv]
  nlinarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem residual_root (hg : 0 < g) (k : ℕ) :
    Real.sqrt (residual g k) = g * (1/2:ℝ)^k := by
  have he : (1/4:ℝ)^k = ((1/2:ℝ)^k)^2 := (Posterior.target_eq k).symm
  rw [Scales.residual, he, ← mul_pow,Real.sqrt_sq (by positivity)]

def allowance (C t : ℝ) := C * Real.sqrt t * (1 + Real.log t⁻¹)^2

theorem scalar_allowance (hC : 0 < C) (hg : 0 < g) (hs : g ≤ 1/2)
    (hη : 0 ≤ η) (hle : η ≤ residual g k) :
    g * (C * ((k:ℝ)+1)^2 * (1/2:ℝ)^k) ≤ allowance C (residual g k + η) := by
  have hl := depth_le_log hg hs hη hle
  calc
    _ = C * Real.sqrt (residual g k) * ((k:ℝ)+1)^2 := by rw [residual_root hg]; ring
    _ ≤ _ := by
      unfold allowance
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right hη)) hC.le)
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)

theorem clearing_bound (hC : 0 < C) (hg : 0 < g) (hs : g ≤ 1/2)
    (hη : 0 ≤ η) (hle : η ≤ residual g k) (u : Stream) :
    |W.clearing g k u| ≤ allowance C (residual g k + η) := by
  rw [clearing,abs_mul, abs_of_pos hg]
  exact (mul_le_mul_of_nonneg_left (W.tail k u) hg.le).trans (scalar_allowance hC hg hs hη hle)

theorem ordinary_bound (hC : 0 < C) (hg : 0 < g) (hs : g ≤ 1/2)
    (hη : 0 ≤ η) (hle : η ≤ residual g k) (u : Stream) :
    |W.ordinary g η k u| ≤ allowance (2*C) (residual g k + η) := by
  have hw := (weight_bounds hg k hη hle).1
  have hr : 1/2 ≤ Real.sqrt (weight g η k) := Real.le_sqrt_of_sq_le (by linarith)
  have hr' : 0 < Real.sqrt (weight g η k) := by linarith
  have hc : g / Real.sqrt (weight g η k) ≤ 2 * g := by
    rw [div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_left hr hg.le]
  rw [ordinary, abs_mul, abs_of_pos (div_pos hg hr')]
  refine (mul_le_mul hc (W.jump k u) (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = g * (2*C * ((k:ℝ)+1)^2 * (1/2:ℝ)^k) := by ring
    _ ≤ _ := scalar_allowance (by positivity) hg hs hη hle

end Anderson.Realization
