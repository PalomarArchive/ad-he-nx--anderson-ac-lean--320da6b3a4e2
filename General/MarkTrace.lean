module

public import General.History

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Reconstruct the latest labels and persistence required by the
pending-site bound from one-step facts at the end of each stage. -/
noncomputable section
namespace Anderson.History
open AndersonAC.S78 Set
open scoped Classical

variable {d m n₀ : ℕ} {Ω : Type}

def cluster (C : ℝ) (P : ℕ → Torus d m → Set Ω) (j : ℕ) (x : Torus d m) (ω : Ω) : Prop :=
  ∃ S : Finset (Torus d m), x ∈ S ∧ stageScale 1 j m ^ (-nu d) < (S.card : ℝ) ∧
    (∀ y ∈ S, ω ∈ P j y) ∧ (∀ y ∈ S,
      physicalDistance d m x y ≤ C * (4 : ℝ) ^ ((8 + nu d) * (j : ℝ)))

def freshMark (C : ℝ) (B : BirthLabel (Torus d m) → Set Ω)
    (j : ℕ) (x : Torus d m) (ω : Ω) : Prop :=
  ∃ a, a.scale = j ∧ ω ∈ B a ∧
    physicalDistance d m x a.anchor ≤ C * (4 : ℝ) ^ ((8 + nu d) * (j : ℝ))

structure Marks (d m n₀ : ℕ) (Ω : Type) where
  pending : ℕ → Torus d m → Set Ω
  birth : BirthLabel (Torus d m) → Set Ω
  C : ℝ
  empty : ∀ j ≤ n₀, ∀ x, pending j x = ∅
  step : ∀ j, n₀ ≤ j → ∀ x ω, ω ∈ pending (j+1) x →
    freshMark C birth (j+1) x ω ∨
    (ω ∈ pending j x ∧ (clearingScheduled (j+1) m → cluster C pending (j+1) x ω))

namespace Marks
variable (M : Marks d m n₀ Ω)

structure Traces (j : ℕ) (x : Torus d m) (ω : Ω) (a : BirthLabel (Torus d m)) : Prop where
  occurred : n₀ < a.scale ∧ a.scale ≤ j ∧ ω ∈ M.birth a
  nearby : physicalDistance d m x a.anchor ≤
    M.C * (4 : ℝ) ^ ((8 + nu d) * (a.scale : ℝ))
  earlier : ∀ r < j, a.scale ≤ r → ω ∈ M.pending r x
  large : clearingScheduled j m → a.scale = j ∨ cluster M.C M.pending j x ω

theorem exists_traces (j : ℕ) (x : Torus d m) (ω : Ω) (h : ω ∈ M.pending j x) :
    ∃ a, M.Traces j x ω a := by
  induction j with
  | zero =>
    rw [M.empty _ (Nat.zero_le _) _] at h
    contradiction
  | succ j ih =>
    by_cases hj : n₀ ≤ j
    · rcases M.step j hj x ω h with ⟨a,hs,hb,hn⟩ | ⟨hp,hc⟩
      · refine ⟨a,⟨by omega,hs.le,hb⟩,?_,?_,fun _ => Or.inl hs⟩
        · rwa [hs]
        · intro r hr hw
          omega
      · obtain ⟨a,ha⟩ := ih hp
        refine ⟨a,⟨ha.occurred.1,ha.occurred.2.1.trans (Nat.le_succ j),ha.occurred.2.2⟩,
          ha.nearby,?_,fun hs => Or.inr (hc hs)⟩
        intro r hr hw
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
        · exact ha.earlier r hlt hw
        · exact hp
    · rw [M.empty _ (by omega) _] at h
      contradiction

def latest (j : ℕ) (x : Torus d m) (ω : Ω) : BirthLabel (Torus d m) :=
  if h : ω ∈ M.pending j x then Classical.choose (M.exists_traces j x ω h)
  else ⟨j,.tile,x⟩

theorem latest_spec (j : ℕ) (x : Torus d m) (ω : Ω) (h : ω ∈ M.pending j x) :
    M.Traces j x ω (M.latest j x ω) := by
  rw [latest,dif_pos h]
  exact Classical.choose_spec (M.exists_traces j x ω h)

def trace : PendingHistory d m n₀ Ω where
  pending := M.pending
  birth := M.birth
  latest := M.latest
  C := M.C
  initial := M.empty n₀ le_rfl
  latestOccurred := fun j x ω h => (M.latest_spec j x ω h).occurred
  latestNearby := fun j x ω h => (M.latest_spec j x ω h).nearby
  persistence := fun j r x ω _ hr h ha => (M.latest_spec j x ω h).earlier r hr ha
  dichotomy := fun j x ω _ hs h => (M.latest_spec j x ω h).large hs

end Marks
end Anderson.History
