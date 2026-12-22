module

public import General.PreLaw
public import General.Anchors
public import General.SweepConstruction

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Prepend all the preliminary decisions to a process of ordinary
and clearing trials. The initial decisions are chronological even when
their birth labels have the same scale as the first ordinary trials. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78

abbrev count (d m : ℕ) (g : ℝ) := Fintype.card (Block d m g)

variable {d m : ℕ} {g H : ℝ}
variable (T : ∀ j : Block d m g, PreScore j H)
variable (B : BirthProcess (Sample d m)) (h : blocks d m g (count d m g) ≤ B.history 0)

def timeline (g : ℝ) (B : BirthProcess (Sample d m))
    (h : blocks d m g (count d m g) ≤ B.history 0) :
    Filtration ℕ (inferInstance : MeasurableSpace (Sample d m)) where
  seq i := if i < count d m g then blocks d m g i else B.history (i-count d m g)
  mono' := by
    intro i j hij
    dsimp only
    by_cases hj : j < count d m g
    · rw [if_pos (hij.trans_lt hj),if_pos hj]
      exact (blocks d m g).mono hij
    · rw [if_neg hj]
      split
      · rename_i hi
        exact ((blocks d m g).mono hi.le).trans (h.trans (B.history.mono (Nat.zero_le _)))
      · exact B.history.mono (Nat.sub_le_sub_right hij _)
  le' := by
    intro i
    split
    · exact (blocks d m g).le i
    · exact B.history.le _

theorem timeline_before {i : ℕ} (hi : i ≤ count d m g) :
    blocks d m g i ≤ timeline g B h i := by
  change _ ≤ if i < count d m g then blocks d m g i else B.history (i-count d m g)
  split
  · exact le_rfl
  · exact ((blocks d m g).mono hi).trans (h.trans (B.history.mono (Nat.zero_le _)))

theorem timeline_after {i : ℕ} (hi : count d m g ≤ i) :
    timeline g B h i = B.history (i-count d m g) := if_neg (not_lt.mpr hi)

def joined (T : ∀ j : Block d m g, PreScore j H) (B : BirthProcess (Sample d m))
    (h : blocks d m g (count d m g) ≤ B.history 0) : BirthProcess (Sample d m) where
  history := timeline g B h
  event i := if i < count d m g then (T (blockAt d m g i)).rejected else B.event (i-count d m g)
  scale i := if i < count d m g then startDepth g+1 else B.scale (i-count d m g)
  adapted := by
    intro i
    by_cases hi : i < count d m g
    · rw [if_pos hi]
      apply timeline_before B h (show i+1 ≤ count d m g from hi)
      have hh := (T (blockAt d m g i)).rejected_known
      rw [number_at hi] at hh
      exact hh
    · rw [if_neg hi,timeline_after B h (by omega),
        show i+1-count d m g = i-count d m g+1 by omega]
      exact B.adapted _

theorem joined_event (i : ℕ) :
    (joined T B h).event (count d m g+i) = B.event i := by simp [joined]
theorem joined_scale (i : ℕ) :
    (joined T B h).scale (count d m g+i) = B.scale i := by simp [joined]
theorem joined_early (j : Block d m g) :
    (joined T B h).event (number j) = (T j).rejected := by
  have hn : number j < count d m g := (Fintype.equivFin _ j).isLt
  simp only [joined,if_pos hn]
  exact congrArg (fun l => (T l).rejected) (blockAt_number j)

theorem joined_slot {P : Law} (W : Split P (rarity d)) (hH : 1 ≤ H)
    (hg : 0 < g) (hs : g ≤ 1) (hn : 1 ≤ startDepth g) (hm : 4*startDepth g ≤ m)
    (ha : ∀ j, (T j).Admissible)
    (hb : ∀ i, ∀ A, MeasurableSet[B.history i] A →
      W.Swept (ranks capacity) (2*d) H g (B.scale i) A (B.event i)) :
    ∀ i, W.SweepSlot (ranks capacity) (2*d) H g (joined T B h) i := by
  intro i
  by_cases hi : i < count d m g
  · let j := blockAt d m g i
    have hj : number j = i := number_at hi
    left
    refine ⟨j.val,(T j).crossing,block_nonempty j,?_,?_,?_⟩
    · simp only [joined,if_pos hi]
    · rw [← hj,joined_early]
      exact Set.Subset.refl _
    · intro A hA
      have hh : MeasurableSet[blocks d m g (number j)] A := by
        rw [hj]
        change MeasurableSet[timeline g B h i] A at hA
        have ht : timeline g B h i = blocks d m g i := if_pos hi
        rwa [ht] at hA
      exact ⟨unseen_before j hh,Or.inr fun hp =>
        ⟨startDepth g,le_rfl,by omega,Nat.le_succ _,
          (T j).monitored (ha j) W hH hg hs hn hm hh hp⟩⟩
  · right
    intro A hA
    change MeasurableSet[timeline g B h i] A at hA
    rw [timeline_after B h (by omega)] at hA
    simpa only [joined,if_neg hi] using hb _ A hA

end Anderson.Scheduling
