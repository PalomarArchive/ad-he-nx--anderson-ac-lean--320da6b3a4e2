module

public import General.Lane

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A physical lane supplies all the conditional numerical witnesses
for its journal entries, with earlier events restricted to each piece. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Lane
open MeasureTheory Scales Split Set Function AndersonAC.S78 StageBoxes
open scoped Classical
set_option maxHeartbeats 1500000
attribute [local instance] Piece.inhabited

variable {P : Law} {d m j s : ℕ} {u : Fin 3} {g H C : ℝ}
variable {W : Split P (rarity d)} {U : Anchors d m g} {J : Journal d m}
variable {L : Pieces d m j (laneStart d m s u) g} {D : Lane W U H C s u L}

theorem written.cells (hw : D.written J) (hL : L.remembers J)
    (hd : 1 ≤ d) (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m)
    (l : ℕ) (hl : laneStart d m s u ≤ l) (hu : l < laneEnd d m s u) :
    J.cells W g C l := by
  let K := Σ k, D.jobs k l
  let A (p : K) := (L.cell p.1).domain
  refine ⟨K,inferInstance,A,fun p => (L.cell p.1).known,?_,?_,?_⟩
  · rintro ⟨k,i⟩ ⟨w,z⟩ h
    by_cases hw : k = w
    · subst w
      have hh : i = z :=
        Subtype.ext ((D.round k).job_inj (i.property.trans z.property.symm))
      subst z
      exact False.elim (h rfl)
    · exact L.separate hw
  · rw [hw _ hl hu]
    intro ω hω
    obtain ⟨k,hk,hf⟩ := mem_iUnion.mp hω
    obtain ⟨i,_⟩ := mem_iUnion.mp hf
    exact mem_iUnion.mpr ⟨⟨k,i⟩,hk⟩
  · rintro ⟨k,⟨i,hi⟩⟩ _
    have hc : (decode d m l).1.1 = (D.round k).scale := by
      rw [in_lane.mp ⟨hl,hu⟩,D.scale k]
    rw [hc]
    let r := D.round k
    let T := ((D.F k i).entry.trial (D.adapted k)).score
      ((D.F k i).entry.ready (D.adapted k)) MeasurableSet.univ
    have hm' : r.memory (r.job i) ≤ T.entryInfo := r.entry i
    have h₀ : (L.cell k).space ≤ r.memory (r.job i) := D.enters k i
    have hA := hm' _ (h₀ _ (L.cell k).retained)
    have hdet : (L.cell k).domain ∩ J.event (decode d m l) ⊆ T.crossing := by
      rw [hw _ hl hu,D.restricted,← hi,D.flag_at]
      exact inter_subset_right
    refine ⟨T.detect hA hdet,le_trans (info.start hd hn hm _) hm',?_⟩
    intro v hv
    exact hm' _ (hw.previous hL k (D.bounds k i).2.le h₀ v (hv.trans_eq hi.symm))

end Anderson.Scheduling.Schedule.Replay.Lane
