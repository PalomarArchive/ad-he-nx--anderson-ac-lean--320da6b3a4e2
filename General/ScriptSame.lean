module

public import General.Script

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Future extensions cannot change the active set, pending sites or
potential at a finished stage. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set Function AndersonAC.S78
open scoped Classical

variable {P : Law} {d m j a b s : ℕ} {u : Fin 3} {g H C E K : ℝ}
variable {W : Split P (rarity d)} {U : Anchors d m g}

theorem lane_succ (j : ℕ) :
    laneEnd d m j 0 = laneStart d m j 1 ∧ laneEnd d m j 1 = laneStart d m j 2 ∧
      laneEnd d m j 2 = laneStart d m (j+1) 0 := by
  simp only [laneStart,laneEnd]
  exact ⟨rfl,rfl,by congr 1;omega⟩

theorem lane_le (s : ℕ) (u : Fin 3) : laneStart d m s u ≤ laneEnd d m s u :=
  (lane_bounds s u (0 : Torus d m)).1.trans (lane_bounds s u _).2.le

theorem beforeOrdinary (j : ℕ) : laneEnd d m j 1 ≤ laneStart d m (j+1) 0 := by
  rw [(lane_succ _).2.1,← (lane_succ _).2.2]
  exact lane_le _ _

theorem beforeClear (j : ℕ) : laneEnd d m j 0 ≤ laneEnd d m j 1 := by
  rw [(lane_succ _).1]
  exact lane_le _ _

namespace Script

abbrev play (W : Split P (rarity d)) (T : ∀ i : Block d m g, PreScore i H)
    (U : Anchors d m g) (X : Script d m g) := states W T U X.J X.R

abbrev interim (W : Split P (rarity d)) (T : ∀ i : Block d m g, PreScore i H)
    (U : Anchors d m g) (X : Script d m g) (j : ℕ) :=
  fun ω => middle W U X.J X.R j ω (play W T U X j ω)

namespace Keeps
variable {X Y : Script d m g} (h : X.Keeps Y a)
include h

theorem remembers {L : Pieces d m j a g} (hL : L.remembers X.J) :
    L.remembers Y.J := by
  intro k l hl
  rw [h.events l hl]
  exact hL _ _ hl

theorem same_losses (hj : laneEnd d m (j+1) 0 ≤ a) (ω : Sample d m) :
    losses U Y.J j ω = losses U X.J j ω := by
  ext x
  simp only [losses,Finset.mem_filter]
  rw [h.flag (j+1) 0 _ ((lane_bounds _ _ _).2.trans_le hj)]

theorem same_middle (hj : laneEnd d m (j+1) 0 ≤ a)
    (ω : Sample d m) (p : Potential (Torus d m)) :
    middle W U Y.J Y.R j ω p = middle W U X.J X.R j ω p := by
  have he : Y.R.replacement j = X.R.replacement j := h.values _ hj
  simp only [middle,h.same_losses hj]
  apply congrArg
  funext x
  rw [deltaValue,deltaValue,h.same_losses hj,he]

theorem same_bad (hj : laneEnd d m j 1 ≤ a) (ω : Sample d m) :
    bad Y.J j ω = bad X.J j ω := by
  ext x
  simp only [bad,Finset.mem_filter]
  rw [h.flag j 1 _ ((lane_bounds _ _ _).2.trans_le hj)]

theorem same_inspect (hj : laneEnd d m j 1 ≤ a) (ω : Sample d m) :
    Y.R.inspect j ω = X.R.inspect j ω := by
  funext x
  change (Y.D j x).inspected ω = (X.D j x).inspected ω
  rw [h.trials j x ((lane_bounds _ _ _).2.trans_le hj)]

theorem same_next (hj : laneEnd d m (j+1) 1 ≤ a)
    (ω : Sample d m) (p : Potential (Torus d m)) :
    nextState W U Y.J Y.R j ω p = nextState W U X.J X.R j ω p := by
  simp only [nextState,h.same_middle ((beforeClear _).trans hj),commit,
    h.same_bad hj,h.same_inspect hj]

variable (W : Split P (rarity d)) (T : ∀ i : Block d m g, PreScore i H) (U : Anchors d m g)

theorem same_play (hj : laneEnd d m j 1 ≤ a) :
    play W T U Y j = play W T U X j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h₀ := (beforeOrdinary j).trans ((lane_le _ _).trans ((beforeClear _).trans hj))
    funext ω
    have hh := congrFun (ih h₀) ω
    unfold play at *
    rw [states,states]
    split
    · rw [hh,h.same_next hj]
    · rfl

theorem same_interim (hj : laneEnd d m (j+1) 0 ≤ a) :
    interim W T U Y j = interim W T U X j := by
  have h₀ := (beforeOrdinary j).trans ((lane_le _ _).trans hj)
  funext ω
  unfold interim
  rw [h.same_play W T U h₀,h.same_middle hj]

end Keeps
end Script
end Anderson.Scheduling.Schedule.Replay
