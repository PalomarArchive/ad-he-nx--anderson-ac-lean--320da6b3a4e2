module

public import General.ConcreteComparisonLoss

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Transfer the neutral charge bounds through both deformations.
The diagonal denominator uses the new reference at each survivor. -/
noncomputable section
namespace Anderson.Scheduling.Recenter.Loss
open AndersonAC

variable {p C t : ℝ} (h : Loss p C t)
include h

theorem charges {I : Type} [Fintype I] (L : Finset I) (y : I → ℝ) (r r' : I → ℂ)
    (hp : 0 < p) (hr : ∀ i ∈ L, p ≤ (r i).im) (hclose : ‖r' - r‖ ≤ t ^ (0.35 * S78.delta)) :
    (∑ i ∈ L, y i ^ 2 / (r i).im ^ 2) ≤
      (1 + t ^ (0.005 * S78.delta) / 100) * (∑ i ∈ L, y i ^ 2 / (r' i).im ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hdiff : |(r' i).im - (r i).im| ≤ t ^ (0.35 * S78.delta) := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm (r' - r) i).trans hclose)
  have he := h.scaled hp (hr i hi) hdiff
  rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (hp.trans_le (hr i hi)))
    (sq_pos_of_pos ((half_pos hp).trans_le he.1))]
  exact (mul_le_mul_of_nonneg_left he.2 (sq_nonneg _)).trans_eq (by ring)

theorem form {cL CL C₀ C₁ X Y Z U V V' W : ℝ}
    (hC : 0 ≤ C) (hCL : 0 ≤ CL) (hC₁ : 2*C₀ ≤ C₁)
    (hX : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V') (hW : 0 ≤ W)
    (hl : X / (1 + t ^ (0.10 * S78.delta)) ≤ Y)
    (hu : Y ≤ X / (1 - t ^ (0.10 * S78.delta)))
    (hl' : (1 + C * t ^ (0.35 * S78.delta))⁻¹ * Y ≤ Z)
    (hu' : Z ≤ (1 - C * t ^ (0.35 * S78.delta))⁻¹ * Y)
    (hdiag : V ≤ (1 + t ^ (0.005 * S78.delta) / 100) * V')
    (h₁ : cL * (t*t) * W ≤ X)
    (h₂ : X ≤ C₀ * U + CL * (t*t) * W)
    (h₃ : X ≤ (1 + t ^ (0.005 * S78.delta)) * V + CL * t * W) :
    cL/4 * (t*t) * W ≤ Z ∧
    Z ≤ C₁ * U + (2*CL) * (t*t) * W ∧
    Z ≤ (1 + 1.1 * t ^ (0.005 * S78.delta)) * V' + (2*CL)*t*W := by
  let q := t ^ (0.005 * S78.delta)
  have ht := h.positive
  have hq : 0 ≤ q := Real.rpow_nonneg ht.le _
  have hq' : 1+q/100 ≤ 2 := by linarith [show q ≤ 1 from h.cap]
  obtain ⟨hlow,hup⟩ := h.sandwich hC hX hl hu hl' hu'
  refine ⟨?_,?_,hup.trans ?_⟩
  · linarith
  · have hb := hup.trans (mul_le_mul_of_nonneg_right hq' hX)
    linarith [mul_le_mul_of_nonneg_right hC₁ hU]
  · have hq₀ : 0 ≤ 1+q/100 := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left h₃ hq₀) ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have hD := mul_le_mul_of_nonneg_left hdiag
        (show 0 ≤ (1+q/100)*(1+q) by positivity)
      rw [← mul_assoc] at hD
      rw [← mul_assoc]
      exact hD.trans (mul_le_mul_of_nonneg_right h.sharp_factor hV)
    · exact (mul_le_mul_of_nonneg_right hq' (show 0 ≤ CL*t*W by positivity)).trans_eq (by ring)

end Anderson.Scheduling.Recenter.Loss
