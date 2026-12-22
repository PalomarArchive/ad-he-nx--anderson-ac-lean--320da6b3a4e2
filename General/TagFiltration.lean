module

public import General.Order
public import General.ProbeHidden

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A filtration for the preliminary sweep. It may inspect all tags,
untouched streams and past numerical data. It cannot depend on an
unconsumed scheduling rank or a mark that remains to be installed. -/
noncomputable section
namespace Anderson.Scheduling.Order
open MeasureTheory Set Split Seeds

variable {b : ℕ → ℕ} {I ι : Type} [DecidableEq I] [Fintype I] [Nonempty I]
variable [DecidableEq ι] [Fintype ι] (O : Order b I) (e : I ↪ ι)

def pastMarks (k : ℕ) : MeasurableSpace (Trial b ι) where
  MeasurableSet' A := MeasurableSet A ∧
    (∀ n, k ≤ n → ∀ u v : Fin (b (O.index n)+1),
      (exchange (O.index n) u v) ⁻¹' A = A) ∧
    (∀ (i : I) (z : Trial b ι × ℝ) (s : Stream) (x : ℝ), i ∈ O.rem k z.1.1 →
      (insertStream (e i) ((z,x),s) ∈ A ↔ insertStream (e i) ((z,0),s) ∈ A))
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ _ => rfl,fun _ _ _ _ _ => Iff.rfl⟩
  measurableSet_compl := by
    intro A h
    exact ⟨h.1.compl,fun n hn u v => by rw [preimage_compl,h.2.1 n hn u v],
      fun i z s x hi => not_congr (h.2.2 i z s x hi)⟩
  measurableSet_iUnion := by
    intro f h
    refine ⟨MeasurableSet.iUnion fun n => (h n).1,?_,?_⟩
    · intro n hn u v
      rw [preimage_iUnion]
      exact congrArg iUnion (funext fun l => (h l).2.1 n hn u v)
    · intro i z s x hi
      rw [mem_iUnion,mem_iUnion]
      exact exists_congr fun l => (h l).2.2 i z s x hi

def tagFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Trial b ι)) where
  seq := O.pastMarks e
  mono' := by
    intro k l hkl A hA
    exact ⟨hA.1,fun n hn => hA.2.1 n (hkl.trans hn),fun i z s x hi =>
      hA.2.2 i z s x (O.anti z.1.1 hkl hi)⟩
  le' := fun _ _ h => h.1

theorem swap_earlier {l n : ℕ} (h : l < n) (z : Tape b)
    (u v : Fin (b (O.index n) + 1)) :
    transposeRank (O.index n) u v z (O.index l) = z (O.index l) := by
  have he : O.index l ≠ O.index n := fun h' => h.ne (O.injective h')
  rw [transposeRank,permutations,Function.update_of_ne he]
  rfl

theorem rank_history (k : ℕ) {β : Type} (f : Tape b → β)
    (hf : ∀ x y, (∀ l < k, x (O.index l) = y (O.index l)) → f x = f y) :
    @Measurable _ β (O.tagFiltration e k) ⊤ (fun ω => f ω.1) := by
  intro B hB
  refine ⟨measurable_fst (O.meas_by_ranks k f hf hB),?_,fun _ _ _ _ _ => Iff.rfl⟩
  intro n hn u v
  ext ω
  change f (transposeRank (O.index n) u v ω.1) ∈ B ↔ f ω.1 ∈ B
  rw [hf _ ω.1 (fun _ hl => O.swap_earlier (hl.trans_le hn) ω.1 u v)]

theorem rem_known (k : ℕ) :
    @Measurable _ (Finset I) (O.tagFiltration e k) ⊤ (fun ω => O.rem k ω.1) :=
  O.rank_history e k _ (fun _ _ h => O.respects h)

theorem next_respects (k : ℕ) (x y : Tape b)
    (h : ∀ l < k+1, x (O.index l) = y (O.index l)) :
    O.nextSite k x = O.nextSite k y := by
  rw [nextSite,nextSite,O.respects (k := k) (x := x) (y := y) (fun l hl => h l (by omega)),
    h k (by omega)]

theorem next_known (k : ℕ) :
    @Measurable _ I (O.tagFiltration e (k+1)) ⊤ (fun ω => O.nextSite k ω.1) :=
  O.rank_history e (k+1) _ (O.next_respects k)

end Anderson.Scheduling.Order
