module

public import General.ConcreteContinuationPartial
public import General.ScriptSame

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Prefix stability for every numerical clearing state, including
the pending set determined by earlier failed inspections. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open AndersonAC AndersonAC.S78 Scales Split
open scoped Classical

variable {P : Law} {d m j n : ℕ} {g H : ℝ} {X Y : Script d m g}

theorem Script.Keeps.same_partial (h : X.Keeps Y n) (W : Split P (rarity d))
    (T : ∀ i : Block d m g, PreScore i H) (U : Anchors d m g)
    (hd : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g) (hm : 4*startDepth g ≤ m)
    (hj : startDepth g ≤ j) (hjm : j < m)
    (ha : laneStart d m (j+1) 1 ≤ n) (hb : n ≤ laneEnd d m (j+1) 1) :
    partialState W T U Y.J Y.R j n = partialState W T U X.J X.R j n := by
  induction n,ha using Nat.le_induction with
  | base =>
    funext ω
    rw [partial_first W T U _ _ hd hg hk hm hj hjm, partial_first W T U _ _ hd hg hk hm hj hjm]
    exact congrFun (h.same_interim W T U (lane_succ _).1.le) ω
  | succ n ha ih =>
    have hh := ih (h.shorten (Nat.le_succ n)) (Nat.le_of_succ_le hb)
    have h₀ : laneEnd d m (j+1) 0 ≤ n+1 := ((lane_succ _).1.le.trans ha).trans (Nat.le_succ _)
    have h₁ := (beforeOrdinary j).trans ((lane_le _ _).trans h₀)
    let z := (decode d m n).2
    have hz : atSite (j+1) 1 z = n := by
      have hh' := in_lane.mp (And.intro ha hb)
      rw [atSite,← hh']
      exact (decode d m).symm_apply_apply _
    funext ω
    have hs : Metric.snapshot W T U Y.J Y.R j ω = Metric.snapshot W T U X.J X.R j ω :=
      congrArg Potential.pending (congrFun (h.same_interim W T U h₀) ω)
    have hp : states W T U Y.J Y.R j ω = states W T U X.J X.R j ω :=
      congrFun (h.same_play W T U h₁) ω
    have hM : Y.R.inspect (j+1) ω z = X.R.inspect (j+1) ω z := by
      change (Y.D (j+1) z).inspected ω = (X.D (j+1) z).inspected ω
      rw [h.trials _ _ (by omega)]
    have hf : z ∈ bad Y.J (j+1) ω ↔ z ∈ bad X.J (j+1) ω := by
      simp only [bad,Finset.mem_filter,h.flag (j+1) 1 z (by omega)]
    rw [← hz,partial_next,partial_next,hz,hh,hs,hp,hM,propext hf]

end Anderson.Scheduling.Schedule.Replay
