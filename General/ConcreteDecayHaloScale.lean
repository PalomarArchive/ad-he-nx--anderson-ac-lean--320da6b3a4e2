module

public import General.ConcreteDecayLane
public import AndersonAC.S78Geom.Geometry

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale comparisons for the halo radius and the size of one committed
group. The torus embedding argument follows Yao Xu, AgentS78/
Construction/StagePhaseStart (Apache-2.0), with an enlarged radius. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT

def radius (d : ℕ) (t : ℝ) : ℝ := 512 * t ^ (-8 - nu d)
def haloFactor : ℝ := 512 * 4^8

variable {d j m : ℕ} {u t : ℝ}

theorem scale_radius (d : ℕ) (ht : 0 < t) {C : ℝ} (hC : 512 ≤ C) :
    t ^ (-8 - nu d) ≤ radius d t ∧ radius d t ≤ C * t ^ (-8 - nu d) :=
  ⟨le_mul_of_one_le_left (by positivity) (by norm_num),
    mul_le_mul_of_nonneg_right hC (by positivity)⟩

theorem scale_interval (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1) (hj : j ≤ m) :
    (1/4:ℝ) / 4^j ≤ stageScale u j m ∧ stageScale u j m ≤ 2/(4:ℝ)^j := by
  obtain ⟨hu₁,hu₂⟩ := hu
  have hp : 0 < u := by linarith
  constructor
  · exact (div_le_div_of_nonneg_right hu₁.le (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · have h := div_le_div_of_nonneg_left hp.le (by positivity : 0 < (4:ℝ)^j)
      (pow_le_pow_right₀ (by norm_num) hj)
    have h' := div_le_div_of_nonneg_right hu₂ (by positivity : 0 ≤ (4:ℝ)^j)
    unfold stageScale
    rw [show (2:ℝ) = 1+1 by norm_num,add_div]
    linarith

theorem scale_pos (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1) (j m : ℕ) : 0 < stageScale u j m := by
  have hp : 0 < u := by linarith [hu.1]
  unfold stageScale
  positivity

theorem inverse_eight (ht : 0 < t) : t ^ (-(8:ℝ)) = (t⁻¹)^8 := by
  rw [Real.rpow_neg ht.le,inv_pow]
  norm_cast

theorem radius_bounds (d : ℕ) (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1) (hj : j ≤ m) :
    2 * stageScale u j m ^ (-nu d) * separationRadius j ≤ radius d (stageScale u j m) ∧
    radius d (stageScale u j m) ≤ haloFactor * stageScale u j m ^ (-nu d) * separationRadius j := by
  let t := stageScale u j m
  have ht : 0 < t := scale_pos hu _ _
  obtain ⟨hl,hh⟩ := scale_interval hu hj
  have hl' : t⁻¹ ≤ 4 * (4:ℝ)^j := by
    rw [← one_div,div_le_iff₀ ht]
    rw [div_le_iff₀ (by positivity)] at hl
    unfold t
    linarith
  have hh' : (4:ℝ)^j ≤ 2 * t⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀' ht]
    exact (le_div_iff₀ (by positivity)).mp hh
  have h₁ := pow_le_pow_left₀ (by positivity) hl' 8
  have h₂ := pow_le_pow_left₀ (by positivity) hh' 8
  rw [mul_pow] at h₁ h₂
  have hsep : separationRadius j = ((4:ℝ)^j)^8 := by
    rw [separationRadius,← pow_mul,Nat.mul_comm j 8]
  have he : radius d t = 512 * (t ^ (-nu d) * (t⁻¹)^8) := by
    rw [radius,show (-8 - nu d : ℝ) = -nu d + -8 by ring,Real.rpow_add ht,inverse_eight ht]
  have hp : 0 ≤ t ^ (-nu d) := by positivity
  change 2 * t ^ (-nu d) * separationRadius j ≤ radius d t ∧
    radius d t ≤ haloFactor * t ^ (-nu d) * separationRadius j
  rw [he,hsep,haloFactor]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₂ hp]
  · linarith only [mul_le_mul_of_nonneg_left h₁ hp]

theorem radius_embedded (hd : 1 ≤ d) (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1)
    (hj : j ≤ m) (hm : 2 ≤ m) :
    400 * radius d (stageScale u j m) < (OAI.Anderson.sideLength m : ℝ) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  let a := (4 : ℝ) ^ (-((j : ℝ) + 1))
  have hapos : 0 < a := Real.rpow_pos_of_pos h4 _
  have hta : a ≤ stageScale u j m := by
    refine le_trans (le_of_eq ?_) (scale_interval hu hj).1
    unfold a
    rw [Real.rpow_neg h4.le,Real.rpow_add h4,Real.rpow_one,Real.rpow_natCast]
    field_simp
  have hneg : -8 - nu d ≤ 0 := by linarith [(nu_range hd).1]
  have hstep := Real.rpow_le_rpow_of_nonpos hapos hta hneg
  have he : a ^ (-8 - nu d) = (4:ℝ) ^ (((j:ℝ)+1) * (8 + nu d)) := by
    unfold a
    rw [← Real.rpow_mul h4.le]
    congr 1
    ring
  have hexp : ((j:ℝ)+1) * (8+nu d) ≤ ((9*m+9:ℕ):ℝ) := by
    have hjm : (j:ℝ) ≤ m := by exact_mod_cast hj
    push_cast
    nlinarith [(nu_range hd).2]
  have hbound : stageScale u j m ^ (-8 - nu d) ≤ (4:ℝ)^(9*m+9) := by
    rw [he] at hstep
    rw [← Real.rpow_natCast]
    exact hstep.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  have hL : (OAI.Anderson.sideLength m : ℝ) = (4:ℝ)^(9*m+9) * 4^(11*m-9) := by
    rw [← pow_add,show 9*m+9+(11*m-9)=20*m by omega]
    simp [OAI.Anderson.sideLength]
  have hpow : 400 * (512:ℝ) < (4:ℝ)^(11*m-9) :=
    (by norm_num : (400:ℝ) * 512 < 4^10).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [hL,radius,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 400*512)).trans_lt
    (by rw [mul_comm]; exact mul_lt_mul_of_pos_left hpow (by positivity))

theorem heat_dominates (ht : 0 < t) (ht1 : t ≤ 1) (h : t ≤ 2/(4:ℝ)^j) :
    ((4:ℝ)^j + (heatLimit t : ℝ)) ≤ 5 * (heatLimit t : ℝ) := by
  have hi : (4:ℝ)^j ≤ 2 * t⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀' ht]
    exact (le_div_iff₀ (by positivity)).mp h
  have hr : t⁻¹ ≤ t ^ (-1 - heatExponent) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num [heatExponent,S78.delta])
  have hf : t ^ (-1 - heatExponent) < (heatLimit t : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  have h₂ : (1:ℝ) ≤ heatLimit t := by
    have he : 1 ≤ heatLimit t := (Nat.le_floor (by simpa using h₁.trans hr))
    exact_mod_cast he
  linarith

end Anderson.Scheduling.Schedule.Replay.Metric
