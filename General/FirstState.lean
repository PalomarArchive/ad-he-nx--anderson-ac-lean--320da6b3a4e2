module

public import General.BlockReject
public import General.TerminalState

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The numerical potential immediately after the preliminary block
decisions. A rejected tile is never charged a partial deletion. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set OAI.Anderson
open scoped Classical

variable {d m : ℕ} {g C : ℝ} (T : ∀ j : Block d m g, PreScore j C)
variable (ω : Sample d m)

def firstState : Potential (Torus d m) where
  live := activeAfter ω (numerics T ω)
  pending := Finset.univ.filter fun i => ω ∈ (T (home g i)).rejected
  V := fun i => if i ∈ activeAfter ω (numerics T ω) then 0 else g * mark i ω

theorem pending_iff (i : Torus d m) :
    i ∈ (firstState T ω).pending ↔ ω ∈ (T (home g i)).rejected := by simp [firstState]

theorem first_tracks {P : Law} (W : Split P (rarity d)) (hm : startDepth g ≤ m) :
    Potential.Tracks W g ω.2 (startDepth g) (firstState T ω) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact (remains T ω hm i).mpr (Or.inl ((pending_iff T ω i).mp hi))
  · intro i hi
    have hu : i ∉ activeAfter ω (numerics T ω) := hi
    have hh := (terminal_iff ω (numerics T ω) hm i).mp (Finset.mem_compl.mpr hu)
    simp [firstState,hu,Split.sample,hh.2,mark]
  · intro i hi hp
    have hu : i ∈ activeAfter ω (numerics T ω) := hi
    have hh := ((remains T ω hm i).mp hu).resolve_left (mt (pending_iff T ω i).mpr hp)
    refine ⟨hh,?_⟩
    simp [firstState,hu,W.reveal.zero]

theorem pending_known (i : Torus d m) :
    MeasurableSet[blocks d m g (number (home g i)+1)] {ω | i ∈ (firstState T ω).pending} := by
  simp only [pending_iff,Set.setOf_mem_eq]
  exact (T (home g i)).rejected_known

end Anderson.Scheduling
