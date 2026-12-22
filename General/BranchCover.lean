module

public import General.LaterScore
public import General.Placement

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A later job can depend on a discrete branch of the retained
history. Each branch specifies a concrete scheduled trial. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set Function AndersonAC AndersonAC.S78
open AndersonAC.AgentS45

variable {P : Law} {d m : ℕ} {H g : ℝ} (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j H)
variable (B : BirthProcess (Sample d m)) (h : blocks d m g (count d m g) ≤ B.history 0)

def Branches (D : ℕ) (H g : ℝ) (n : ℕ) (A F : Set (Sample d m)) : Prop :=
  ∃ (K : Type) (_ : Countable K) (r : K → Set (Sample d m)),
    (∀ i, MeasurableSet (r i)) ∧ Pairwise (Disjoint on r) ∧ (⋃ i, r i) ⊆ A ∧
    A ∩ F ⊆ ⋃ i, r i ∩ F ∧ ∀ i, 0 < (W.random (ranks capacity) _).real (r i) →
      Nonempty (LaterScore W D H g n m (r i) F)

def Jobs (H g : ℝ) (B : BirthProcess (Sample d m)) : Prop :=
  ∀ i A, MeasurableSet[B.history i] A →
    Branches W (2*d) H g (B.scale i) A (B.event i)

theorem Branches.cover {n D : ℕ} {A F : Set (Sample d m)} (ha : Branches W D H g n A F) :
    W.Partitioned (ranks capacity) D H g n A F := by
  obtain ⟨K,hK,r,hr,hd,hs,hu,ht⟩ := ha
  refine ⟨K,hK,r,hr,hd,hs,hu,?_⟩
  intro i
  by_cases hp : 0 < (W.random (ranks capacity) _).real (r i)
  · obtain ⟨S⟩ := ht i hp
    exact S.swept
  · exact Or.inr fun hh => (hp hh).elim

theorem single_cover {n D : ℕ} {A F : Set (Sample d m)}
    (hA : MeasurableSet A) (hv : W.Swept (ranks capacity) D H g n A F) :
    W.Partitioned (ranks capacity) D H g n A F :=
  ⟨Unit,inferInstance,fun _ => A,fun _ => hA,fun _ _ h => False.elim (h (Subsingleton.elim _ _)),
    by simp,(fun _ hx => mem_iUnion.mpr ⟨(),hx⟩),fun _ => hv⟩

theorem estimates {H : ℝ} (hH : 1 ≤ H) :
    ∃ t > 0, ∀ g, 0 < g → g < t → g ≤ 1 → 1 ≤ startDepth g →
    ∀ m : ℕ, 4*startDepth g ≤ m →
    ∀ (T : ∀ j : Block d m g, PreScore j H) (B : BirthProcess (Sample d m))
      (h : blocks d m g (count d m g) ≤ B.history 0),
    (∀ j, (T j).Admissible) → Jobs W H g B →
    ∀ a c : ℝ, 4*a ≤ eta → 4*c ≤ eta →
    ∀ i, W.LocalEstimate (ranks capacity) g a c (joined T B h) i := by
  obtain ⟨u,hu,G⟩ := W.partitioned_bound (2*d) hH
  refine ⟨u,hu,?_⟩
  intro g hg hgu hs hn m hm T B h ha hb a c hea hec i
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
        have h₀ : timeline g B h i = blocks d m g i := if_pos hi
        rwa [h₀] at hA
      refine ⟨unseen_before j hh,G g hg hgu a hea m _ _ (ranks capacity) A _
        (single_cover W ((blocks d m g).le _ _ hh) (Or.inr fun hp => ?_))⟩
      exact ⟨startDepth g,le_rfl,by omega,Nat.le_succ _,
        (T j).monitored (ha j) W hH hg hs hn hm hh hp⟩
  · right
    intro A hA
    change MeasurableSet[timeline g B h i] A at hA
    rw [timeline_after B h (by omega)] at hA
    simp only [joined,if_neg hi]
    exact G g hg hgu c hec _ _ _ (ranks capacity) _ _ (Branches.cover W (hb _ A hA))

end Anderson.Scheduling
