module

public import General.ConcreteComparisonLag

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Quantitative loss from deletion and reset. The coefficient for the
diagonal term is enlarged by a tenth only at this first transition. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open AndersonAC Filter Topology

structure Loss (p C t : ℝ) : Prop where
  positive : 0 < t
  small : t ≤ 1
  deletion : t ^ (0.10 * S78.delta) ≤ t ^ (0.005 * S78.delta) / 1000
  correction : C * t ^ (0.35 * S78.delta) ≤ t ^ (0.005 * S78.delta) / 1000
  movement : t ^ (0.35 * S78.delta) ≤ (t ^ (0.005 * S78.delta) / 1000) * p

theorem losses {p : ℝ} (hp : 0 < p) (C : ℝ) :
    ∃ t₀ > 0, ∀ {t : ℝ}, 0 < t → t < t₀ → Loss p C t := by
  have he : 0.005 * S78.delta < 0.10 * S78.delta := by norm_num [S78.delta]
  have hs : 0.005 * S78.delta < 0.35 * S78.delta := by norm_num [S78.delta]
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, Loss p C t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one),
      LogLoss.spend 1000 0 he, LogLoss.spend (1000*C) 0 hs, LogLoss.spend (1000/p) 0 hs]
      with t ht ht' h₁ h₂ h₃
    simp only [pow_zero,mul_one] at h₁ h₂ h₃
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at h₃
    exact ⟨ht, ht', by linarith, by linarith, by linarith⟩
  obtain ⟨u,hu,H⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hh
  exact ⟨u,hu,fun {_} ht hs => H (show _ ∈ Set.Ioo 0 u from ⟨ht,hs⟩)⟩

namespace Loss
variable {p C t : ℝ} (h : Loss p C t)
include h

theorem cap : t ^ (0.005 * S78.delta) ≤ 1 :=
  Real.rpow_le_one h.positive.le h.small (by norm_num [S78.delta])

theorem scaled {a b : ℝ} (hp : 0 < p) (ha : p ≤ a) (hm : |b-a| ≤ t ^ (0.35 * S78.delta)) :
    p/2 ≤ b ∧ b^2 ≤ (1 + t ^ (0.005 * S78.delta) / 100) * a^2 := by
  let q := t ^ (0.005 * S78.delta)
  have hq : 0 ≤ q := Real.rpow_nonneg h.positive.le _
  have hq' : q ≤ 1 := h.cap
  have hm' : |b-a| ≤ q / 1000 * p := hm.trans h.movement
  have hl : p/2 ≤ b := by linarith [(abs_le.mp hm').1, mul_le_mul_of_nonneg_right hq' hp.le]
  have hu : b ≤ (1 + q / 1000) * a := by
    linarith [(abs_le.mp hm').2, mul_le_mul_of_nonneg_left ha hq]
  have hc : (1 + q/1000)^2 ≤ 1 + q/100 := by nlinarith
  refine ⟨hl, (pow_le_pow_left₀ (by linarith : 0 ≤ b) hu 2).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem sandwich {X Y Z : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hl : X / (1 + t ^ (0.10 * S78.delta)) ≤ Y)
    (hu : Y ≤ X / (1 - t ^ (0.10 * S78.delta)))
    (hl' : (1 + C * t ^ (0.35 * S78.delta))⁻¹ * Y ≤ Z)
    (hu' : Z ≤ (1 - C * t ^ (0.35 * S78.delta))⁻¹ * Y) :
    X / 4 ≤ Z ∧ Z ≤ (1 + t ^ (0.005 * S78.delta) / 100) * X := by
  let q := t ^ (0.005 * S78.delta)
  let a := t ^ (0.10 * S78.delta)
  let b := C * t ^ (0.35 * S78.delta)
  have hq : 0 ≤ q := Real.rpow_nonneg h.positive.le _
  have hq' : q ≤ 1 := h.cap
  have ha : 0 ≤ a := Real.rpow_nonneg h.positive.le _
  have hb : 0 ≤ b := mul_nonneg hC (Real.rpow_nonneg h.positive.le _)
  have ha' : a ≤ q/1000 := h.deletion
  have hb' : b ≤ q/1000 := h.correction
  have hp : 0 < 1-a := by linarith
  have hr : 0 < 1-b := by linarith
  have he : (1+a) * (1+b) ≤ 4 := mul_le_mul (by linarith : 1+a ≤ 2)
    (by linarith : 1+b ≤ 2) (by linarith) (by norm_num) |>.trans (by norm_num)
  have he' : 1 ≤ (1 + q/100) * ((1-a)*(1-b)) := by
    have hc : 1 - q/500 ≤ (1-a)*(1-b) := by nlinarith [mul_nonneg ha hb]
    exact (show 1 ≤ (1 + q/100)*(1 - q/500) by nlinarith).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [← div_eq_inv_mul] at hl' hu'
  constructor
  · have hh := (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ 1+b)).trans hl'
    rw [div_div] at hh
    exact (div_le_div_of_nonneg_left hX (by positivity) he).trans hh
  · have hh := hu'.trans (div_le_div_of_nonneg_right hu hr.le)
    rw [div_div] at hh
    refine hh.trans ((div_le_iff₀ (mul_pos hp hr)).mpr ?_)
    exact (le_mul_of_one_le_left hX he').trans_eq (by ring)

theorem sharp_factor :
    (1 + t ^ (0.005 * S78.delta) / 100) * (1 + t ^ (0.005 * S78.delta)) *
      (1 + t ^ (0.005 * S78.delta) / 100) ≤ 1 + 1.1 * t ^ (0.005 * S78.delta) := by
  let q := t ^ (0.005 * S78.delta)
  have hq : 0 ≤ q := Real.rpow_nonneg h.positive.le _
  have hq' : q ≤ 1 := h.cap
  have hh : q^2 ≤ q := by nlinarith
  have hh' : q^3 ≤ q^2 := by nlinarith [mul_le_mul_of_nonneg_left hh hq]
  change (1 + q/100)*(1 + q)*(1 + q/100) ≤ 1 + 1.1*q
  linarith

end Loss
end Anderson.Scheduling.Recenter
