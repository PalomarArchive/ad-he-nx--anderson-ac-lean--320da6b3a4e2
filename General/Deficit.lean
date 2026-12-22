module

public import General.SharpGamma
public import General.PhysicalInputs

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The variance in a deletion or clearing slot is t − η. Both
corrections to the moment expansions are uniform over all prestates. -/
noncomputable section
namespace Anderson.Sharp
open MeasureTheory AndersonAC.S45 LogLoss

variable {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

theorem Statistics.close {μ : Measure Ω} {s : AndersonAC.S45.State I} {x : I} {ξ : Ω → ℝ}
    {C t V K : ℝ} (H : Statistics μ t V K s x ξ)
    (ht : 0 < t) (hC : 1 ≤ C) (hg : ‖s.g x x‖ ≤ C) (hv : |1-V| ≤ 4 * Real.sqrt t) :
    GammaEstimate μ t (K + 4*C) s x ξ := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hv' : ‖(V:ℂ)-1‖ ≤ 4*C * Real.sqrt t := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact hv.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  constructor
  · filter_upwards [H.pointwise] with ω hw
    exact ⟨hw.1.trans (le_add_of_nonneg_right (by positivity)),hw.2⟩
  · let z := (Real.sqrt t:ℂ) * (s.r x - s.g x x * (V:ℂ))
    have hz : z + s.z t x = (Real.sqrt t:ℂ) * s.g x x * (1-(V:ℂ)) := by
      change z + (Real.sqrt t:ℂ) * (s.g x x - s.r x) = _
      unfold z
      ring
    have hb : ‖z + s.z t x‖ ≤ 4*C*t := by
      rw [hz,norm_mul,norm_mul, ← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)) hv (abs_nonneg _)
        (by positivity)).trans_eq ?_
      calc
        _ = 4*C*(Real.sqrt t)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt ht.le]
    rw [add_mul]
    let a := ∫ ω, gamma t s x (ξ ω) ∂μ
    change ‖a + s.z t x‖ ≤ _
    rw [show a + s.z t x = (a - z) + (z + s.z t x) by abel]
    exact (norm_add_le _ _).trans (add_le_add H.centered hb)
  · rw [add_mul]
    let a := ∫ ω, gamma t s x (ξ ω)^2 ∂μ
    change ‖a - 1‖ ≤ _
    rw [show a - 1 = (a - (V:ℂ)) + ((V:ℂ)-1) by abel]
    exact (norm_add_le _ _).trans (add_le_add H.second hv')
  · rw [add_mul]
    refine (abs_sub_le _ V _).trans (add_le_add H.norm_second ?_)
    rw [abs_sub_comm]
    exact hv.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

theorem with_deficit {C L t η : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (ht : 0 < t) (ht' : t ≤ 1) (hη : 0 ≤ η) (hd : η/t ≤ 4*t)
    (hsmall : Real.sqrt t * L < (4*C^2)⁻¹)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : AndersonAC.S45.State I)
    (x : I) (ξ : Ω → ℝ) (hs : ‖s.g x x‖ + ‖s.r x‖ ≤ C)
    (hM : ScalarLaw μ t (1-η/t) L ξ) :
    GammaEstimate μ t (60*C^5*L + 4*C) s x ξ := by
  apply (statistics hC hL ht hsmall μ s x ξ hs hM).close ht hC
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hs)
  rw [sub_sub_cancel,abs_of_nonneg (div_nonneg hη ht.le)]
  exact hd.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) (by norm_num))

end Anderson.Sharp
