module

public import General.ConcreteDecayWave
public import General.ConcreteProgramReplay

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The terminal pseudometric of the actual live set satisfies the same
uniform lower bound at every scale. This follows by induction from the
tag test and a cap on each committed inspection, without additional
hypotheses on the uncommitted sites. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open Scales Split AndersonAC AndersonAC.S78 History
open scoped Classical

variable {P : Law} {d m j : ℕ} {g H : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (U : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

def CountBound (g : ℝ) (ω : Sample d m) : Prop :=
  ∀ k, startDepth g < k → k ≤ m → ∀ c ∉ bad J k ω,
    (R.inspect k ω c).card ≤ heatLimit (level g k m)

theorem states_metric_strong (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hn : 2 ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (h : initial g m ≤ Metric.smallLevel)
    (ω : Sample d m) (hb : CountBound J R g ω) (hj : startDepth g ≤ j) (hjm : j ≤ m) :
    ∀ u v, Metric.slope j * physicalDistance d m u v - Metric.error (level g j m) ≤
      terminalDistance (nnGraph d m) (states W T U J R j ω).liveᶜ u v := by
  induction j,hj using Nat.le_induction with
  | base =>
    intro u v
    rw [states_first,level_start]
    have ht := (prefix_bounds ω (numerics T ω) hd hg hs hn hm
      (visitCount d m g) le_rfl).2.2 u v
    exact (sub_le_sub (mul_le_mul_of_nonneg_right (Metric.slope_le hn)
      (Nat.cast_nonneg _)) (Metric.reach_le hd hg h)).trans ht
  | succ k hk ih =>
    intro u v
    rw [states_next W T U J R hk,live_next]
    exact Metric.wave_metric k _ _ _ _ hd hg hs hn hk hjm h
      (hb (k+1) (by omega) hjm) (ih (by omega)) u v

/-- This is the metric hypothesis for the two-port off-diagonal estimate. -/
theorem states_metric (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hn : 2 ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (h : initial g m ≤ Metric.smallLevel)
    (ω : Sample d m) (hb : CountBound J R g ω) (hj : startDepth g ≤ j) (hjm : j ≤ m)
    (u v : Torus d m) :
    physicalDistance d m u v / 2 - (level g j m) ^ (-1.03 : ℝ) ≤
      terminalDistance (nnGraph d m) (Finset.univ \ (states W T U J R j ω).live) u v := by
  rw [← Finset.compl_eq_univ_sdiff]
  refine le_trans ?_ (states_metric_strong W T U J R hd hg hs hn hm h ω hb hj hjm u v)
  rw [show physicalDistance d m u v / 2 = 1 / 2 * physicalDistance d m u v by ring]
  exact sub_le_sub (mul_le_mul_of_nonneg_right (Metric.half_le j) (Nat.cast_nonneg _)) le_rfl

end Anderson.Scheduling.Schedule.Replay
