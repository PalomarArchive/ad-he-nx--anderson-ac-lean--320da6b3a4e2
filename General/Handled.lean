module

public import General.Phases

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A clearing batch records exactly which sites the attempts touch.
A failed attempt marks its footprint and leaves the potential fixed.
A successful attempt installs the true core and the revealed exterior.
These choices determine both the live potential and the changes to the
pending set. -/
noncomputable section
namespace Anderson.Potential
open Split Scales

variable {I : Type} [Fintype I] [DecidableEq I] {P : Law} {p : ℝ}
variable (W : Split P p) (g : ℝ) (x : I → Input) (j : ℕ) (fresh : I → Prop)

inductive Batch : Potential I → Potential I → Finset I → Prop where
  | none (s : Potential I) : Batch s s ∅
  | failed {s t : Potential I} {U : Finset I}
      (h : Batch s t U) (B : Finset I) (hf : ∀ i ∈ B, fresh i) :
      Batch s (t.markPending B t.V) (U ∪ B)
  | passed {s t : Potential I} {U : Finset I}
      (h : Batch s t U) (core exterior : Finset I) (he : exterior ⊆ t.live \ t.pending) :
      Batch s (t.complete (core ∪ exterior) (clearValues W g x j t core))
        (U ∪ (core ∪ exterior))

variable {W g x j fresh} {s t : Potential I} {U : Finset I}

theorem Batch.clear (h : Batch W g x j fresh s t U) : Clearings W g x j s t := by
  induction h with
  | none => exact .none s
  | failed _ B _ ih => exact .rollback ih B
  | passed _ core exterior he ih => exact .commit ih core exterior he

theorem Batch.pending (h : Batch W g x j fresh s t U) :
    (s.pending \ U ⊆ t.pending) ∧ (∀ i ∈ t.pending, i ∈ s.pending \ U ∨ fresh i) := by
  induction h with
  | none => simp; exact fun _ h => Or.inl h
  | @failed t U _ B hf ih =>
    constructor
    · intro i hi
      obtain ⟨hp,hu⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_union_left _ (ih.1 (Finset.mem_sdiff.mpr ⟨hp,(Finset.notMem_union.mp hu).1⟩))
    · intro i hi
      by_cases hb : i ∈ B
      · exact Or.inr (hf i hb)
      have ht := (Finset.mem_union.mp hi).resolve_right (fun hh => hb (Finset.mem_inter.mp hh).1)
      rcases ih.2 i ht with hu|hnew
      · obtain ⟨hp,hout⟩ := Finset.mem_sdiff.mp hu
        exact Or.inl (Finset.mem_sdiff.mpr ⟨hp,Finset.notMem_union.mpr ⟨hout,hb⟩⟩)
      · exact Or.inr hnew
  | @passed t U _ core exterior _ ih =>
    constructor
    · intro i hi
      obtain ⟨hp,hu⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨h₁,h₂⟩ := Finset.notMem_union.mp hu
      exact Finset.mem_sdiff.mpr ⟨ih.1 (Finset.mem_sdiff.mpr ⟨hp,h₁⟩),h₂⟩
    · intro i hi
      obtain ⟨ht,hc⟩ := Finset.mem_sdiff.mp hi
      rcases ih.2 i ht with hu|hnew
      · obtain ⟨hp,hout⟩ := Finset.mem_sdiff.mp hu
        exact Or.inl (Finset.mem_sdiff.mpr ⟨hp,Finset.notMem_union.mpr ⟨hout,hc⟩⟩)
      · exact Or.inr hnew

end Anderson.Potential
