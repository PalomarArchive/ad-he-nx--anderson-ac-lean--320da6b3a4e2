module

public import General.ConcreteDecayPhase
public import General.ConcreteDecayHalo

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The two physical endpoints and active-set invariants of the route
associated with a replay. No probabilistic argument is needed here. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT Sweep
open scoped Classical

variable {P : Law} {d m j : ℕ} {g H : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (V : Anchors d m g)
variable (J : Journal d m) (R : Record d m) (ω : Sample d m)
variable (hd : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g)
  (hm : 4*startDepth g ≤ m) (hj : startDepth g ≤ j)

include hd hg hk hm hj in
theorem states_track (hjm : j ≤ m) :
    Potential.Tracks W g ω.2 j (states W T V J R j ω) := by
  refine tracked_history W T ω hg (by omega)
    (fun k => states W T V J R k ω) (states_first W T V J R ω) ?_ j hj hjm
  intro k h _
  exact (action W T V J R hd (by omega) hk (show (d:ℝ) ≤ d from le_rfl) k h ω).phase
    (action_actual W T V J R hd (by omega) hk le_rfl k h ω)

include hd hg hk hm hj in
theorem middle_track (hjm : j < m) :
    Potential.Tracks W g ω.2 (j+1) (middle W V J R j ω (states W T V J R j ω)) := by
  have hs := states_track W T V J R ω hd hg hk hm hj hjm.le
  apply (hs.failed (losses V J j ω) (states W T V J R j ω).V).advance hg hj hjm.le
  intro i hi hp
  have hh := Finset.notMem_union.mp hp
  exact ite_eq_right (Finset.notMem_union.mpr ⟨hh.1,fun hl => hh.2 (Finset.mem_inter.mpr ⟨hl,hi⟩)⟩)

def laneAt (hj : startDepth g ≤ j) (hjm : j < m) : Lane d m :=
  ⟨j+1,snapshot W T V J R j ω,(states W T V J R j ω).live,R.inspect (j+1) ω,
    bad J (j+1) ω,Nat.succ_pos _,snapshot_sub W T V J R (hj.trans hjm.le) j ω⟩

include hd hg hk hm hj in
def route (hjm : j < m) : Route d m where
  lane := laneAt W T V J R ω hj hjm
  incoming := middle W V J R j ω (states W T V J R j ω)
  outgoing := states W T V J R (j+1) ω
  actual := fun i => g * W.sample (ω.2 i)
  before_live := rfl
  after_live := by
    rw [Lane.last,states_next W T V J R hj,live_next]
    rfl
  before_true := (middle_track W T V J R ω hd hg hk hm hj hjm).terminal
  after_true := (states_track W T V J R ω hd hg hk hm (by omega) hjm).terminal
  retain := by
    intro i hi
    rw [states_next W T V J R hj] at hi ⊢
    simp only [nextState,commit,Potential.complete,Potential.markPending,removed_union] at hi ⊢
    rw [ite_eq_right (Finset.mem_sdiff.mp hi).2,ite_self]

variable (hjm : j < m)

include hd hg hk hm in
theorem lane_half (hs : g ≤ 1) (a : Fin ((laneAt W T V J R ω hj hjm).length+1)) :
    Fintype.card (Torus d m) ≤ 2 * ((laneAt W T V J R ω hj hjm).active a).card :=
  current_half W T V J R hd hg hs hk hm hj hjm ω ((laneAt W T V J R ω hj hjm).cut a)

include hd hg hk hm in
theorem lane_metric (hs : g ≤ 1) (h : initial g m ≤ smallLevel)
    (hb : CountBound J R g ω) (a : Fin ((laneAt W T V J R ω hj hjm).length+1)) :
    SplitSweep.MetricBound ((laneAt W T V J R ω hj hjm).active a) (level g (j+1) m) := by
  intro u v
  rw [← Finset.compl_eq_univ_sdiff]
  refine le_trans ?_ (current_metric W T V J R (by omega) hg hs (by omega) hm h ω hb hj hjm
    ((laneAt W T V J R ω hj hjm).cut a) u v)
  rw [show physicalDistance d m u v / 2 = 1 / 2 * physicalDistance d m u v by ring]
  exact sub_le_sub (mul_le_mul_of_nonneg_right (half_le _) (Nat.cast_nonneg _)) le_rfl

end Anderson.Scheduling.Schedule.Replay.Metric
