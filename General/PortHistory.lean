module

public import General.Reserve
public import General.TagProtocol

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A filtration for one ordinary, clearing or final block. A history
can inspect past bits, all other sites, and the rank draw once used.
A fresh sign is reserved for each slot, including pending and retry slots. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set Seeds

structure Ports (I ι : Type) where
  order : Order capacity I
  site : I ↪ ι
  aux : I ↪ ℕ
  free : ∀ l k, order.index l ≠ coin k
  /-- Streams at sign-only slots may already have been inspected by
  a clearing that rolled back. Only the reserved sign must be fresh. -/
  physical : I → Bool

variable {I ι : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable [Fintype ι] [DecidableEq ι]

namespace Ports
variable (U : Ports I ι)

def pastPorts (depth k : ℕ) : MeasurableSpace (Trial capacity ι) where
  MeasurableSet' A := MeasurableSet A ∧
    (∀ n, k ≤ n → ∀ u v : Fin (capacity (U.order.index n)+1),
      (exchange (U.order.index n) u v) ⁻¹' A = A) ∧
    (∀ (i : I) (z : Exterior (Tape capacity) ι), i ∈ U.order.rem k z.1.1.1 → U.physical i = true →
      MeasurableSet[past depth] {s | insertStream (U.site i) (z,s) ∈ A}) ∧
    (∀ (i : I) (ω : Trial capacity ι), i ∈ U.order.rem k ω.1 →
      (flip (U.aux i) ω ∈ A ↔ ω ∈ A))
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ _ => rfl,fun _ _ _ _ =>
    @MeasurableSet.empty _ (past depth),fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := by
    intro A h
    exact ⟨h.1.compl,fun n hn u v => by rw [preimage_compl,h.2.1 n hn u v],
      fun i z hi hp => (h.2.2.1 i z hi hp).compl,fun i ω hi => not_congr (h.2.2.2 i ω hi)⟩
  measurableSet_iUnion := by
    intro f h
    refine ⟨MeasurableSet.iUnion fun n => (h n).1,?_,?_,?_⟩
    · intro n hn u v
      rw [preimage_iUnion]
      exact congrArg iUnion (funext fun l => (h l).2.1 n hn u v)
    · intro i z hi hp
      simp only [mem_iUnion,Set.setOf_exists]
      exact MeasurableSet.iUnion fun l => (h l).2.2.1 i z hi hp
    · intro i ω hi
      rw [mem_iUnion,mem_iUnion]
      exact exists_congr fun l => (h l).2.2.2 i ω hi

def history (depth : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Trial capacity ι)) where
  seq := U.pastPorts depth
  mono' := by
    intro k l hkl A hA
    exact ⟨hA.1,fun n hn => hA.2.1 n (hkl.trans hn),
      fun i z hi => hA.2.2.1 i z (U.order.anti z.1.1.1 hkl hi),
      fun i ω hi => hA.2.2.2 i ω (U.order.anti ω.1 hkl hi)⟩
  le' := fun _ _ h => h.1

theorem flip_irrelevant (k a : ℕ) (ω : Trial capacity ι) :
    (flip a ω).1 (U.order.index k) = ω.1 (U.order.index k) := by
  simp [flip,exchange,transposeRank,permutations,U.free]

theorem next_flip (k a : ℕ) (ω : Trial capacity ι) :
    U.order.nextSite k (flip a ω).1 = U.order.nextSite k ω.1 :=
  U.order.next_respects k _ _ (fun l _ => U.flip_irrelevant l a ω)

theorem rank_history (depth k : ℕ) {β : Type} (f : Tape capacity → β)
    (hf : ∀ x y, (∀ l < k, x (U.order.index l) = y (U.order.index l)) → f x = f y) :
    @Measurable _ β (U.history depth k) ⊤ (fun ω => f ω.1) := by
  intro B hB
  refine ⟨measurable_fst (U.order.meas_by_ranks k f hf hB),?_,?_,?_⟩
  · intro n hn u v
    ext ω
    change f (transposeRank (U.order.index n) u v ω.1) ∈ B ↔ f ω.1 ∈ B
    rw [hf _ ω.1 (fun _ hl => U.order.swap_earlier (hl.trans_le hn) ω.1 u v)]
  · intro i z hi hp
    exact (@measurable_const _ _ ⊤ (past depth) (f z.1.1.1)) hB
  · intro i ω hi
    change f (flip (U.aux i) ω).1 ∈ B ↔ f ω.1 ∈ B
    rw [hf _ ω.1 (fun l _ => U.flip_irrelevant l _ ω)]

theorem rem_known (depth k : ℕ) :
    @Measurable _ (Finset I) (U.history depth k) ⊤ (fun ω => U.order.rem k ω.1) :=
  U.rank_history depth k _ (fun _ _ h => U.order.respects h)

theorem next_known (depth k : ℕ) :
    @Measurable _ I (U.history depth (k+1)) ⊤ (fun ω => U.order.nextSite k ω.1) :=
  U.rank_history depth (k+1) _ (U.order.next_respects k)

end Ports
end Anderson.Scheduling
