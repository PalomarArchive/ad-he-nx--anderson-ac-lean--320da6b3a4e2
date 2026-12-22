module

public import General.Pieces
public import General.ConcreteDecayRoute
public import General.ConcreteDecayRollback

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The numerical potential after a chronological prefix of clearing
decisions. A site gets its actual value precisely when it ceases to be
live. Rollbacks keep the potential and enlarge the pending set. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open AndersonAC AndersonAC.S78 Scales Split
open scoped Classical

variable {P : Law} {d m j : ℕ} {g H : ℝ} (W : Split P (rarity d))
variable (T : ∀ i : Block d m g, PreScore i H) (U : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

def partialState (j n : ℕ) (ω : Sample d m) : Potential (Torus d m) where
  live := Metric.current W T U J R j n ω
  pending := Metric.pendingAt J R (j+1) ω (Metric.snapshot W T U J R j ω)
    (states W T U J R j ω).live n ∩ Metric.current W T U J R j n ω
  V i := if i ∈ Metric.current W T U J R j n ω then
    (middle W U J R j ω (states W T U J R j ω)).V i else g * W.sample (ω.2 i)

def clearStep (g : ℝ) (ω : Sample d m) (s : Potential (Torus d m)) (F : Sites d m)
    (fail : Prop) : Potential (Torus d m) :=
  if fail then s.markPending F s.V else s.complete F (fun i => g * W.sample (ω.2 i))

theorem partial_next (j : ℕ) (ω : Sample d m) (z : Torus d m) :
    partialState W T U J R j (atSite (j+1) 1 z + 1) ω =
      clearStep W g ω (partialState W T U J R j (atSite (j+1) 1 z) ω)
        (Metric.footprint (j+1) (Metric.snapshot W T U J R j ω) (states W T U J R j ω).live
          (fun _ => R.inspect (j+1) ω z) z) (z ∈ bad J (j+1) ω) := by
  let A := Metric.snapshot W T U J R j ω
  let L := (states W T U J R j ω).live
  have he : Metric.footprint (j+1) A L (fun _ => R.inspect (j+1) ω z) z =
      Metric.footprint (j+1) A L (R.inspect (j+1) ω) z :=
    Metric.footprint_congr _ _ _ _ rfl
  unfold A L at he
  rw [he]
  simp only [partialState,Metric.current,Metric.during,Metric.blocked_next,
    Metric.pendingAt_next,clearStep]
  by_cases hz : z ∈ bad J (j+1) ω
  · simp only [hz,ite_true,Potential.markPending,Potential.mk.injEq,true_and]
    refine ⟨?_,funext (fun x => (ite_self _).symm)⟩
    ext x
    simp only [Finset.mem_inter,Finset.mem_union]
    tauto
  · simp only [hz,ite_false,Metric.removed_erase _ _ _ _ _ (Nat.succ_pos _),
      Potential.complete,Potential.mk.injEq]
    refine ⟨?_,?_,?_⟩
    · ext x
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
    · ext x
      simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
      tauto
    · funext x
      simp only [Finset.mem_sdiff,Finset.mem_union]
      split_ifs <;> first | rfl | tauto

variable (hd : 2 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hk : d ≤ startDepth g)
  (hm : 4*startDepth g ≤ m) (hj : startDepth g ≤ j) (hjm : j < m)
include hd hg hk hm hj hjm

include hs in
theorem partial_nonempty (ω : Sample d m) (n : ℕ) :
    Nonempty ↥(partialState W T U J R j n ω).live := by
  have hh := Metric.current_half W T U J R hd hg hs hk hm hj hjm ω n
  have hp := Fintype.card_pos (α := Torus d m)
  exact (Finset.card_pos.mp (by omega : 0 < (Metric.current W T U J R j n ω).card)).to_subtype

theorem partial_tracks (ω : Sample d m) (n : ℕ) :
    Potential.Tracks W g ω.2 (j+1) (partialState W T U J R j n ω) := by
  have h := Metric.middle_track W T U J R ω hd hg hk hm hj hjm
  refine ⟨Finset.inter_subset_right,?_,?_⟩
  · intro i hi
    exact ite_eq_right hi
  · intro i hi hpend
    have hc := h.coupled i (Metric.current_sub W T U J R j n ω hi) (fun hp =>
      hpend (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hp,hi⟩))
    exact ⟨hc.1,(ite_eq_left hi).trans hc.2⟩

theorem partial_first (ω : Sample d m) :
    partialState W T U J R j (laneStart d m (j+1) 1) ω =
      middle W U J R j ω (states W T U J R j ω) := by
  let A := Metric.snapshot W T U J R j ω
  let L := (states W T U J R j ω).live
  let n := laneStart d m (j+1) 1
  have hn (z : Torus d m) : ¬ atSite (j+1) 1 z < n := not_lt.mpr (lane_bounds _ _ z).1
  have hc : Metric.current W T U J R j n ω = L := by
    ext x
    simp [Metric.current,Metric.during_mem _ _ _ _ _ _ (Nat.succ_pos _),hn,L]
  have hp : Metric.pendingAt J R (j+1) ω A L n = A := by
    ext x
    simp [Metric.pendingAt_mem,hn]
  have h := Metric.middle_track W T U J R ω hd hg hk hm hj hjm
  change Potential.mk (Metric.current W T U J R j n ω)
    (Metric.pendingAt J R (j+1) ω A L n ∩ Metric.current W T U J R j n ω)
    (fun i => if i ∈ Metric.current W T U J R j n ω then _ else _) = _
  rw [hc,hp,Finset.inter_eq_left.mpr (show A ⊆ L from h.subset)]
  rw [show (fun i => if i ∈ L then
      (middle W U J R j ω (states W T U J R j ω)).V i else g * W.sample (ω.2 i)) =
      (middle W U J R j ω (states W T U J R j ω)).V from
      by funext i; split; rfl; exact (h.terminal i (by assumption)).symm]
  rfl

theorem partial_last (ω : Sample d m) :
    partialState W T U J R j (laneEnd d m (j+1) 1) ω =
      states W T U J R (j+1) ω := by
  let X := Metric.route W T U J R ω hd hg hk hm hj hjm
  let A := Metric.snapshot W T U J R j ω
  let L := (states W T U J R j ω).live
  let n := laneEnd d m (j+1) 1
  have hn (z : Torus d m) : atSite (j+1) 1 z < n := (lane_bounds _ _ z).2
  have hb : Metric.blocked J (j+1) ω n = bad J (j+1) ω := by
    ext z
    simp [Metric.blocked,not_le.mpr (hn z)]
  have hc : Metric.current W T U J R j n ω = (states W T U J R (j+1) ω).live := by
    rw [Metric.current,Metric.during,hb,states_next W T U J R hj,live_next]
    rfl
  have hp : Metric.pendingAt J R (j+1) ω A L n = A ∪
      rollback (j+1) A L (R.inspect (j+1) ω) (bad J (j+1) ω) := by
    rw [Metric.pendingAt,Finset.filter_true_of_mem]
    exact fun z _ => hn z
  have ha := Metric.snapshot_sub W T U J R (hj.trans hjm.le) j ω
  change Potential.mk (Metric.current W T U J R j n ω)
    (Metric.pendingAt J R (j+1) ω A L n ∩ Metric.current W T U J R j n ω)
    (fun i => if i ∈ Metric.current W T U J R j n ω then _ else _) = _
  rw [hc,hp]
  have he := X.last_values
  simp only [Metric.Route.phase,X.after_live] at he
  change (fun i => if i ∈ (states W T U J R (j+1) ω).live then
    (middle W U J R j ω (states W T U J R j ω)).V i else g * W.sample (ω.2 i)) =
      (states W T U J R (j+1) ω).V at he
  rw [he,states_next W T U J R hj]
  simp only [nextState,commit,Potential.markPending,Potential.complete,removed_union,
    Potential.mk.injEq,true_and,and_true]
  ext i
  have hsub : i ∈ A → i ∈ L := fun hi => ha hi
  unfold A L at hsub ⊢
  unfold Metric.snapshot at hsub ⊢
  simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
  tauto

end Anderson.Scheduling.Schedule.Replay
