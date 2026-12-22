module

public import General.TagVisible
public import General.Visit

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Block-level history for the preliminary deletion. The preceding
tiles may keep all of their tags, marks and ordering ranks. No stream
of later conditional bits occurs in this history. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Set Split Seeds OAI.Anderson

variable {d m : ℕ} {g : ℝ}
abbrev Sample (d m : ℕ) := Trial capacity (Torus d m)

def Agrees (g : ℝ) (n : ℕ) (x y : Sample d m) : Prop :=
  (∀ j : Block d m g, number j < n →
    ∀ k, x.1 ((tileOrder j).index k) = y.1 ((tileOrder j).index k)) ∧
  (∀ i, number (home g i) < n →
    (x.2 i).1 = (y.2 i).1 ∧ (x.2 i).2.1 = (y.2 i).2.1)

def previous (d m : ℕ) (g : ℝ) (n : ℕ) : MeasurableSpace (Sample d m) where
  MeasurableSet' A := MeasurableSet A ∧ ∀ x y, Agrees g n x y → (x ∈ A ↔ y ∈ A)
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := by
    intro A h
    exact ⟨h.1.compl,fun x y he => not_congr (h.2 x y he)⟩
  measurableSet_iUnion := by
    intro f h
    refine ⟨MeasurableSet.iUnion (fun i => (h i).1),?_⟩
    intro x y he
    simp only [mem_iUnion]
    exact exists_congr fun i => (h i).2 x y he

def blocks (d m : ℕ) (g : ℝ) : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Sample d m)) where
  seq := previous d m g
  mono' := by
    intro a b hab A h
    refine ⟨h.1,fun x y he => h.2 x y ?_⟩
    exact ⟨fun j hj => he.1 j (hj.trans_le hab),fun i hi => he.2 i (hi.trans_le hab)⟩
  le' := fun _ _ h => h.1

theorem home_of_mem {j : Block d m g} {i : Torus d m} (h : i ∈ startBox m g j.val) :
    home g i = j := Subtype.ext (mem_tile.mp h)

theorem unseen_before (j : Block d m g) {A : Set (Sample d m)}
    (h : MeasurableSet[blocks d m g (number j)] A) :
    Unseen (startBox m g j.val) A := by
  intro z
  let V := (startBox m g j.val)ᶜ
  let f : (V → Input) → Torus d m → Input := fun u i => if hi : i ∈ V then u ⟨i,hi⟩ else 0
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ V
    · simpa only [f,dif_pos hi] using (measurable_pi_apply (X := fun _ : V => Input) ⟨i,hi⟩)
    · simp [f,hi,measurable_const]
  refine ⟨V,disjoint_compl_left, (fun u => (z,f u)) ⁻¹' A, h.1.preimage
    (measurable_const.prodMk hf),?_⟩
  ext x
  refine h.2 (z,f (onSites V x)) (z,x) ⟨fun _ _ _ => rfl,?_⟩
  intro i hi
  have he : i ∈ V := by
    apply Finset.mem_compl.mpr
    intro hx
    exact hi.ne (congrArg number (home_of_mem hx))
  simp [f,he,onSites]

theorem previous_known (j : Block d m g) {A : Set (Sample d m)}
    (h : MeasurableSet[blocks d m g (number j)] A) :
    MeasurableSet[(tileOrder j).tagFiltration (location d m).toEmbedding 0] A := by
  apply (tileOrder j).initial_of_unseen (location d m).toEmbedding
    (location_in_block j) h.1 (unseen_before j h)
  intro k u v
  ext ω
  refine h.2 (exchange _ u v ω) ω ⟨?_,fun _ _ => ⟨rfl,rfl⟩⟩
  intro l hl r
  have hne := distinct_ranks (show l ≠ j from fun he => hl.ne (congrArg number he)) r k
  simp [exchange,transposeRank,permutations,hne]

theorem passed_known (j : Block d m g) {A : Set (Sample d m)}
    (h : MeasurableSet[blocks d m g (number j)] A) :
    MeasurableSet[(tileOrder j).tagFiltration (location d m).toEmbedding 0]
      (A \ preTag m g j.val) :=
  (previous_known j h).diff ((tileOrder j).tag_test_known (location d m).toEmbedding _ _)

end Anderson.Scheduling
