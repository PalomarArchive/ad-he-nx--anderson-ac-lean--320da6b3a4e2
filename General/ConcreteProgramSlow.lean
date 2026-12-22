module

public import General.ConcreteProgramPhysical

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale dependent losses in the adaptive estimates. A coefficient
is admissible if every positive power of t absorbs it. This condition
is stable under all the operations defining the drift constants. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open Filter Topology Scales Split AndersonAC

def Slow (f : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun t => f t * t ^ a) (𝓝[>] (0:ℝ)) (𝓝 0)

namespace Slow
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (c : ℝ) : Slow (fun _ => c) := by
  intro a ha
  simpa using LogLoss.absorb c 0 ha

theorem add (hf : Slow f) (hg : Slow g) : Slow (fun t => f t + g t) := by
  intro a ha
  simpa only [add_mul,add_zero] using (hf _ ha).add (hg _ ha)

theorem sub (hf : Slow f) (hg : Slow g) : Slow (fun t => f t - g t) := by
  intro a ha
  simpa only [sub_mul,sub_zero] using (hf _ ha).sub (hg _ ha)

theorem mul (hf : Slow f) (hg : Slow g) : Slow (fun t => f t * g t) := by
  intro a ha
  have hh := (hf _ (half_pos ha)).mul (hg _ (half_pos ha))
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [mul_mul_mul_comm,← Real.rpow_add ht,add_halves]

theorem div (hf : Slow f) (c : ℝ) : Slow (fun t => f t / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

theorem pow (hf : Slow f) (n : ℕ) : Slow (fun t => f t ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sqrt (hf : Slow f) : Slow (fun t => Real.sqrt (f t)) := by
  intro a ha
  have hh := (hf _ (add_pos ha ha)).sqrt
  rw [Real.sqrt_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [Real.rpow_add ht,← sq,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (by positivity)]

theorem max (hf : Slow f) (hg : Slow g) : Slow (fun t => Max.max (f t) (g t)) := by
  intro a ha
  have hh := (hf _ ha).max (hg _ ha)
  rw [max_self] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  by_cases h : f t ≤ g t
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.le a))]
  · have hh := le_of_not_ge h
    rw [max_eq_left hh,max_eq_left (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ht.le a))]

theorem absorb (hf : Slow f) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f t * t ^ a ≤ b :=
  ((hf _ ha).eventually (gt_mem_nhds hb)).mono fun _ h => le_of_lt h

theorem spend (hf : Slow f) (hab : b < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f t * t ^ a ≤ t ^ b := by
  filter_upwards [self_mem_nhdsWithin,hf.absorb (sub_pos.mpr hab) zero_lt_one] with t ht h
  change 0 < t at ht
  have hh := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.le b)
  rwa [mul_assoc, ← Real.rpow_add ht, sub_add_cancel, one_mul] at hh

theorem scale (C : ℝ) : Slow (loss C) := by
  intro a ha
  simpa only [loss,S45.logFactor,one_div] using LogLoss.absorb (2*C) 2 ha

theorem budget (C c K : ℝ) (d : ℕ) : Slow (trialBudget C c K d) :=
  (const _).max ((const _).max (scale _))

end Slow
end Anderson.Scheduling.Schedule.Replay
