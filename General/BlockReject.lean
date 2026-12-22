module

public import General.PreStopped
public import General.TagDecision

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Preliminary rejection is a joint flag in the history of the next
block. An accepted tile removes exactly its marked points. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set OAI.Anderson
open scoped Classical

variable {d m : ℕ} {g C : ℝ} {j : Block d m g}

theorem seen_tag (j : Block d m g) :
    MeasurableSet[blocks d m g (number j+1)] (preTag m g j.val) := by
  refine ⟨measurable_snd (tag_measurable _ _),?_⟩
  intro x y he
  let V := startBox m g j.val
  have hh (S : Finset (Torus d m)) (hs : S ⊆ V) (k : ℕ) :
      x.2 ∈ many (rarity d) S k ↔ y.2 ∈ many (rarity d) S k := by
    rw [many_iff,many_iff]
    have heq : S.filter (fun i => x.2 i ∈ tagged (rarity d)) =
        S.filter (fun i => y.2 i ∈ tagged (rarity d)) := by
      apply Finset.filter_congr
      intro i hi
      have hm := home_of_mem (hs hi)
      have ht := he.2 i (by rw [hm]; exact Nat.lt_succ_self _)
      simp only [tagged,mem_preimage,ht.1]
    rw [heq]
  have hv (S : Finset (Torus d m)) (k : ℕ) := hh (S ∩ V) Finset.inter_subset_right k
  change x.2 ∈ tagFailure V (reach d g m) ↔ y.2 ∈ tagFailure V (reach d g m)
  simp only [tagFailure,pathFailure,mem_union,mem_setOf_eq,hh V (by exact Finset.Subset.refl _),hv]

def PreScore.rejected (T : PreScore j C) : Set (Sample d m) :=
  preTag m g j.val ∪ T.crossing

theorem PreScore.rejected_known (T : PreScore j C) :
    MeasurableSet[blocks d m g (number j+1)] T.rejected :=
  (seen_tag j).union T.crossing_known

def numerics (T : ∀ j : Block d m g, PreScore j C) (ω : Sample d m) (j : Block d m g) :=
  ω ∉ (T j).crossing

theorem accepts (T : ∀ j : Block d m g, PreScore j C) (ω : Sample d m) (j : Block d m g) :
    accepted ω (numerics T ω) j ↔ ω ∉ (T j).rejected := by
  simp only [accepted,numerics,PreScore.rejected,mem_union]
  tauto

theorem remains (T : ∀ j : Block d m g, PreScore j C) (ω : Sample d m)
    (hm : startDepth g ≤ m) (x : Torus d m) :
    x ∈ activeAfter ω (numerics T ω) ↔ ω ∈ (T (home g x)).rejected ∨ ω.2 x ∉ tagged (rarity d) := by
  rw [survivor_cases ω _ hm,accepts,not_not]

end Anderson.Scheduling
