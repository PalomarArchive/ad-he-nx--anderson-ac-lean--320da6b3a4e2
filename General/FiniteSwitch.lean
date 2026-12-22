module

public import General.IncrementMeas

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Switching the live index set uses a finite measurable partition.
No enumeration of the real-valued entries is used. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory Set
open scoped Classical
variable {α β I : Type} [MeasurableSpace α] [Finite I]

theorem switch_predicate {l : α → I} (hl : ∀ i, MeasurableSet {a | l a = i})
    {p : I → α → Prop} (hp : ∀ i, MeasurableSet {a | p i a}) :
    MeasurableSet {a | p (l a) a} := by
  have he : {a | p (l a) a} = ⋃ i, {a | l a = i} ∩ {a | p i a} := by
    ext a
    simp
  rw [he]
  exact MeasurableSet.iUnion fun i => (hl i).inter (hp i)

theorem switch_values [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    {l : α → I} (hl : ∀ i, MeasurableSet {a | l a = i})
    {f : I → α → β} (hf : ∀ i, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun a => f (l a) a) := by
  letI : Fintype I := Fintype.ofFinite I
  have he : (fun a => f (l a) a) = (fun a => ∑ i, if l a = i then f i a else 0) := by
    funext a
    simp
  rw [he]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    StronglyMeasurable.ite (hl i) (hf i) stronglyMeasurable_const

theorem bool_of_predicate {p : α → Prop} (hp : MeasurableSet {a | p a}) :
    @Measurable α Bool _ ⊤ (fun a => if p a then true else false) := by
  letI : MeasurableSpace Bool := ⊤
  exact Measurable.ite hp measurable_const measurable_const

theorem finset_known {l : α → Finset I} (hl : ∀ i, MeasurableSet {a | i ∉ l a}) (L : Finset I) :
    MeasurableSet {a | l a = L} := by
  have he : {a | l a = L} = ⋂ i, {a | (i ∉ l a ↔ i ∉ L)} := by
    ext a
    simp only [mem_setOf_eq,mem_iInter,not_iff_not,Finset.ext_iff]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ L
  · simp only [hi,not_true_eq_false,iff_false]
    exact (hl i).compl
  · simp only [hi,not_false_eq_true,iff_true]
    exact hl i

end AndersonAC.Monitor
