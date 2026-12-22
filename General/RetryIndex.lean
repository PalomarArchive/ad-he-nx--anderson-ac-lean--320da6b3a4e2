module

public import General.RetryTail

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A total measurable choice of retry. It selects the first
success whenever one exists and returns zero on an infinite failure
path. Subsequent states can use the selected entry as a measurable map. -/
noncomputable section
namespace Anderson.Retry
open MeasureTheory Set
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] (F : ℕ → Set Ω)

theorem attempt_exists (ω : Ω) : ∃ n, ω ∉ F n ∨ ω ∈ ⋂ j, F j := by
  by_cases h : ω ∈ ⋂ j, F j
  · exact ⟨0,Or.inr h⟩
  · have hh : ¬∀ j, ω ∈ F j := fun hh => h (mem_iInter.mpr hh)
    obtain ⟨i,hi⟩ := not_forall.mp hh
    exact ⟨i,Or.inl hi⟩

def selected (ω : Ω) : ℕ := Nat.find (attempt_exists F ω)

theorem selected_meas (h : ∀ i, MeasurableSet (F i)) : Measurable (selected F) :=
  measurable_find (attempt_exists F) (fun k => (h k).compl.union (MeasurableSet.iInter h))

theorem selected_eq {ω : Ω} {n : ℕ} (h : ω ∉ F n) (hp : ∀ k < n, ω ∈ F k) :
    selected F ω = n := by
  refine le_antisymm (Nat.find_min' (attempt_exists F ω) (Or.inl h)) ?_
  by_contra! hlt
  rcases Nat.find_spec (attempt_exists F ω) with hn|hall
  · exact hn (hp _ hlt)
  · exact h (mem_iInter.mp hall n)

theorem selected_zero {ω : Ω} (h : ∀ j, ω ∈ F j) : selected F ω = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (attempt_exists F ω) (Or.inr (mem_iInter.mpr h)))

theorem selected_good {ω : Ω} (hs : ∃ n, ω ∉ F n ∧ ∀ k < n, ω ∈ F k) :
    ω ∉ F (selected F ω) ∧ ∀ k < selected F ω, ω ∈ F k := by
  obtain ⟨n,h,hp⟩ := hs
  rw [selected_eq F h hp]
  exact ⟨h,hp⟩

theorem commit_meas {X : Type} [MeasurableSpace X] (h : ∀ i, MeasurableSet (F i))
    {v : ℕ → Ω → X} (hv : ∀ i, Measurable (v i)) :
    Measurable (fun ω => v (selected F ω) ω) := by
  have hh : Measurable (fun p : Ω × ℕ => v p.2 p.1) :=
    measurable_from_prod_countable_left hv
  exact hh.comp (measurable_id.prodMk (selected_meas F h))

end Anderson.Retry
