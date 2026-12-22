module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Data.Fintype.Pi

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A sequence of decisions made from finite strings of previous flags.
On each branch only the tests along its path are observable. The recurrence
constructs the flags, including on inputs that never follow a given path. -/

noncomputable section
namespace Anderson.Scheduling
open Set MeasureTheory
open scoped Classical

abbrev Word (n : ℕ) := Fin n → Bool

def Word.before {n : ℕ} (b : Word n) (k : Fin n) : Word k.val :=
  fun i => b (Fin.castLT i (i.isLt.trans k.isLt))

structure Decisions (Ω : Type) [MeasurableSpace Ω] where
  ask : ∀ n : ℕ, Word n → Set Ω
  known : ∀ n b, MeasurableSet (ask n b)

namespace Decisions
variable {Ω : Type} [mΩ : MeasurableSpace Ω] (D : Decisions Ω)

def event (n : ℕ) : Set Ω :=
  {ω | ω ∈ D.ask n (fun k => decide (ω ∈ event k.val))}
termination_by n
decreasing_by exact k.isLt

def history (n : ℕ) (ω : Ω) : Word n := fun i => decide (ω ∈ D.event i.val)

theorem event_iff {n : ℕ} {ω : Ω} : ω ∈ D.event n ↔ ω ∈ D.ask n (D.history n ω) := by
  conv => lhs; rw [event]
  rfl

def branch {n : ℕ} (b : Word n) : Set Ω := {ω | D.history n ω = b}

theorem distinct {n : ℕ} {b c : Word n} (h : b ≠ c) :
    Disjoint (D.branch b) (D.branch c) :=
  Set.disjoint_left.mpr fun _ hb hc => h (Eq.trans (Eq.symm hb) hc)

theorem earlier_flag {n : ℕ} {b : Word n} {ω : Ω}
    (h : ω ∈ D.branch b) (k : Fin n) : ω ∈ D.event k ↔ b k = true := by
  change D.history n ω = b at h
  rw [← h]
  simp [history]

theorem path {n : ℕ} (b : Word n) (ω : Ω) :
    ω ∈ D.branch b ↔ ∀ k : Fin n, (ω ∈ D.ask k.val (b.before k) ↔ b k = true) := by
  constructor
  · intro h k
    have hh : D.history k.val ω = b.before k := by
      change D.history n ω = b at h
      rw [← h]
      rfl
    rw [← hh,← D.event_iff]
    exact D.earlier_flag h k
  · intro h
    have H (k : ℕ) (hk : k < n) : D.history n ω ⟨k,hk⟩ = b ⟨k,hk⟩ := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        have hh : D.history k ω = b.before ⟨k,hk⟩ :=
          funext fun l => ih l l.isLt (l.isLt.trans hk)
        have he : ω ∈ D.event k ↔ b ⟨k,hk⟩ = true := by
          rw [D.event_iff,hh]
          exact h ⟨k,hk⟩
        simp [history,he]
    exact funext fun k => H k k.isLt

/-- Only the portions of previous tests inside A need to be observable.
M may differ with every past word and every domain A. -/
theorem observable {n : ℕ} (b : Word n) {A : Set Ω} {M : MeasurableSpace Ω}
    (ha : MeasurableSet[M] A)
    (ht : ∀ k : Fin n, MeasurableSet[M] (A ∩ @Decisions.ask Ω mΩ D k.val (b.before k))) :
    MeasurableSet[M] (A ∩ @branch Ω mΩ D n b) := by
  let V (k : Fin n) := if b k then A ∩ @Decisions.ask Ω mΩ D k.val (b.before k)
    else A \ (A ∩ @Decisions.ask Ω mΩ D k.val (b.before k))
  have hv (k : Fin n) : MeasurableSet[M] (V k) := by
    unfold V
    split
    · exact ht k
    · exact ha.diff (ht k)
  have he : A ∩ @branch Ω mΩ D n b = A ∩ ⋂ k, V k := by
    ext ω
    rw [mem_inter_iff,mem_inter_iff,(@path Ω mΩ D n b ω),mem_iInter]
    by_cases hw : ω ∈ A
    · simp only [hw,true_and]
      apply forall_congr'
      intro k
      cases hb : b k <;> simp [V,hb,hw]
    · simp [hw]
  rw [he]
  exact ha.inter (.iInter hv)

theorem measurable_branch {n : ℕ} (b : Word n) : MeasurableSet (D.branch b) := by
  simpa only [univ_inter] using D.observable b MeasurableSet.univ
    (fun k => MeasurableSet.univ.inter (D.known k.val (b.before k)))

theorem event_eq (n : ℕ) : D.event n = ⋃ b, D.branch b ∩ D.ask n b := by
  ext ω
  rw [D.event_iff,mem_iUnion]
  constructor
  · exact fun h => ⟨D.history n ω,rfl,h⟩
  · rintro ⟨b,hb,h⟩
    change D.history n ω = b at hb
    rwa [hb]

theorem measurable_event (n : ℕ) : MeasurableSet (D.event n) := by
  rw [D.event_eq]
  exact .iUnion fun b => (D.measurable_branch b).inter (D.known n b)

end Decisions
end Anderson.Scheduling
