module

public import General.Lane
public import General.ConcreteLayoutRounds

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Run ordinary or final lanes on any incoming partition. The constants
for the geometric covers and the numerical tests are shared by all
branches, and each scale has a separate interval of tape addresses.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set Function AndersonAC.S78 StageBoxes
open scoped Classical
attribute [local instance] Piece.inhabited
set_option maxHeartbeats 1500000

variable {P : Law} {d m j s : ℕ} {u : Fin 3} {g H C E K : ℝ}
variable {W : Split P (rarity d)} {U : Anchors d m g}

theorem Piece.access {p : Piece d m j (laneStart d m s u) g}
    {B : StageBoxes d m j g H p.live} {R : B.Round U W C}
    (hs : R.scale = s) (hu : R.lane = u)
    (hr : R.active = reveal p.live p.pending) (i : B.Used) :
    p.space ≤ R.memory (R.job i) := by
  have he : laneStart d m s u ≤ R.job i := by
    rw [Round.job,hs,hu]
    exact (lane_bounds _ _ _).1
  refine info.weaken he ?_
  rintro x n ⟨y,rfl,ha,hh⟩
  rw [hr] at ha
  have hy : physicalSite p.live y ∉ p.pending := of_decide_eq_true ha
  refine ⟨j-startDepth g,?_,(StageBoxes.location p.live y).property,hy,rfl⟩
  rcases hh with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact le_rfl
  · exact Nat.le_succ _

namespace Lane

variable (W : Split P (rarity d)) (U : Anchors d m g) (E : ℝ)

def Normal {L : Pieces d m j (laneStart d m (j+1) 0) g}
    (D : Lane W U H C (j+1) 0 L) (K : ℝ) (hj : startDepth g ≤ j)
    (hm : j ≤ m) (hc : 10*H ≤ C) : Prop :=
  ∀ k, D.round k =
    (D.boxes k).ordinaryRound U W C E K (L.cell k).pending (L.cell k).V hj hm hc

def Last {L : Pieces d m m (laneStart d m m 2) g}
    (D : Lane W U H C m 2 L) (K : ℝ) (hm : startDepth g ≤ m) (hc : 10*H ≤ C) : Prop :=
  ∀ k, D.round k =
    (D.boxes k).finalRound U W C E K (L.cell k).pending (L.cell k).V hm hc

theorem normal_exists (L : Pieces d m j (laneStart d m (j+1) 0) g)
    (hK : 0 < K) (hj : startDepth g ≤ j) (hm : j ≤ m) (hc : 10*H ≤ C)
    (hB : ∀ S, Nonempty (StageBoxes d m j g H S)) (hr : CanRepair W (2*d) g C) :
    ∃ D : Lane W U H C (j+1) 0 L, Normal W U E D K hj hm hc := by
  let B (k : L.Key) := Classical.choice (hB (L.cell k).live)
  let R (k : L.Key) := (B k).ordinaryRound U W C E K (L.cell k).pending (L.cell k).V hj hm hc
  have ha (k : L.Key) : (R k).Adapted :=
    (B k).ordinary_adapted U W C E K (L.cell k).pending (L.cell k).V hj hm hc hK
      (fun i => (lane_bounds _ _ _).1) (L.cell k).potential
  choose F hf using fun k => Round.run hr (ha k)
  exact ⟨⟨B,R,fun _ => rfl,fun _ => rfl,fun _ => Piece.access rfl rfl rfl,ha,F,hf⟩,
    fun _ => rfl⟩

theorem last_exists (L : Pieces d m m (laneStart d m m 2) g)
    (hK : 0 < K) (hm : startDepth g ≤ m) (hc : 10*H ≤ C)
    (hB : ∀ S, Nonempty (StageBoxes d m m g H S)) (hr : CanRepair W (2*d) g C) :
    ∃ D : Lane W U H C m 2 L, Last W U E D K hm hc := by
  let B (k : L.Key) := Classical.choice (hB (L.cell k).live)
  let R (k : L.Key) := (B k).finalRound U W C E K (L.cell k).pending (L.cell k).V hm hc
  have ha (k : L.Key) : (R k).Adapted :=
    (B k).final_adapted U W C E K (L.cell k).pending (L.cell k).V hm hc hK
      (fun i => (lane_bounds _ _ _).1) (L.cell k).potential
  choose F hf using fun k => Round.run hr (ha k)
  exact ⟨⟨B,R,fun _ => rfl,fun _ => rfl,fun _ => Piece.access rfl rfl rfl,ha,F,hf⟩,
    fun _ => rfl⟩

end Lane
end Anderson.Scheduling.Schedule.Replay
