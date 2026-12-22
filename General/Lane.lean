module

public import General.RoundPass
public import General.Pieces

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Glue a family of numerical rounds along a countable partition. The
journal at an address has no event when the corresponding physical
tile is empty. On a used tile the journal contains exactly the first
crossing, even when the subsequent sign retry was successful.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set Function AndersonAC.S78 StageBoxes
open scoped Classical
set_option maxHeartbeats 1500000

variable {P : Law} {d m j a b s : ℕ} {u : Fin 3} {g H C : ℝ}
variable {W : Split P (rarity d)} {U : Anchors d m g}

attribute [local instance] Piece.inhabited

structure Lane (W : Split P (rarity d)) (U : Anchors d m g) (H C : ℝ) (s : ℕ) (u : Fin 3)
    {j : ℕ} (L : Pieces d m j (laneStart d m s u) g) where
  boxes : ∀ k, StageBoxes d m j g H (L.cell k).live
  round : ∀ k, (boxes k).Round U W C
  scale : ∀ k, (round k).scale = s
  lane : ∀ k, (round k).lane = u
  enters : ∀ k i, (L.cell k).space ≤ (round k).memory ((round k).job i)
  adapted : ∀ k, (round k).Adapted
  F : ∀ k, Round.Table (adapted k)
  consistent : ∀ k, Round.Consistent (F k)

namespace Lane
variable {L : Pieces d m j (laneStart d m s u) g} (D : Lane W U H C s u L)

theorem at_job (k : L.Key) (i : (D.boxes k).Used) :
    (D.round k).job i = atSite s u ((D.boxes k).anchor U i.val) := by
  rw [Round.job,D.scale k,D.lane k]

theorem bounds (k : L.Key) (i : (D.boxes k).Used) :
    laneStart d m s u ≤ (D.round k).job i ∧ (D.round k).job i < laneEnd d m s u := by
  rw [D.at_job]
  exact lane_bounds _ _ _

abbrev jobs (k : L.Key) (l : ℕ) := {i : (D.boxes k).Used // (D.round k).job i = l}

def localFlag (k : L.Key) (l : ℕ) := ⋃ i : D.jobs k l, Round.flag (D.F k) i.val

def event (l : ℕ) := ⋃ k, (L.cell k).domain ∩ D.localFlag k l

theorem flag_at (k : L.Key) (i : (D.boxes k).Used) :
    D.localFlag k ((D.round k).job i) = Round.flag (D.F k) i := by
  apply Set.Subset.antisymm
  · apply iUnion_subset
    intro b
    rw [(D.round k).job_inj b.property]
  · exact fun _ h => mem_iUnion.mpr ⟨⟨i,rfl⟩,h⟩

theorem local_known (k : L.Key) {l y : ℕ} (hl : l < y) :
    MeasurableSet[(D.round k).memory y] (D.localFlag k l) :=
  MeasurableSet.iUnion fun i => Round.flag_known _ (i.property.trans_lt hl)

theorem event_known (l : ℕ) : MeasurableSet (D.event l) :=
  MeasurableSet.iUnion fun k => (L.cell k).known.inter
    (info.ambient _ (D.local_known k (Nat.lt_succ_self l)))

theorem restricted (k : L.Key) (l : ℕ) :
    (L.cell k).domain ∩ D.event l = (L.cell k).domain ∩ D.localFlag k l := by
  ext ω
  constructor
  · rintro ⟨hk,he⟩
    obtain ⟨b,hb,hf⟩ := mem_iUnion.mp he
    have hh := (L.key_eq hb).symm.trans (L.key_eq hk)
    subst b
    exact ⟨hk,hf⟩
  · exact fun h => ⟨h.1,mem_iUnion.mpr ⟨k,h⟩⟩

def written (J : Journal d m) : Prop :=
  ∀ l, laneStart d m s u ≤ l → l < laneEnd d m s u →
    J.event (decode d m l) = D.event l

variable {D} {J : Journal d m}

theorem written.flag (hw : D.written J) (k : L.Key) (i : (D.boxes k).Used)
    {ω : Sample d m} (hk : ω ∈ (L.cell k).domain) :
    ω ∈ J.event ((s,u),(D.boxes k).anchor U i.val) ↔ ω ∈ Round.flag (D.F k) i := by
  have he := hw _ (D.bounds k i).1 (D.bounds k i).2
  rw [D.at_job,atSite,Equiv.apply_symm_apply] at he
  rw [he,← atSite,← D.at_job,← D.flag_at]
  simpa only [mem_inter_iff,hk,true_and] using
    Set.ext_iff.mp (D.restricted k ((D.round k).job i)) ω

theorem written.previous (hw : D.written J) (hL : L.remembers J)
    (k : L.Key) {y : ℕ} (hy : y ≤ laneEnd d m s u)
    (hs : (L.cell k).space ≤ (D.round k).memory y) :
    ∀ l < y, MeasurableSet[(D.round k).memory y] ((L.cell k).domain ∩ J.event (decode d m l)) := by
  intro l hl
  by_cases h : l < laneStart d m s u
  · exact hs _ (hL k l h)
  rw [hw l (le_of_not_gt h) (hl.trans_le hy),D.restricted]
  exact (hs _ (L.cell k).retained).inter (D.local_known k hl)

end Lane
end Anderson.Scheduling.Schedule.Replay
