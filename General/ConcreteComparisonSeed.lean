module

public import General.ConcreteContinuationEntry
public import General.TerminalState

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial data for the first ordinary sweep on the post-deletion set. -/
noncomputable section
namespace Anderson.Scheduling
open Sweep AndersonAC.S45 OAI.Anderson

def Reentry {d m : ℕ} (E t K : ℝ) (s : Potential (Torus d m)) : Prop :=
  let B := Potential.grid s.V - (E : ℂ) • 1
  ∃ r : s.live → ℂ, Entry B s.live r t K ∧
    ∀ i, (activeState B s.live r t).fourthRow t Finset.univ i ≤ rowCap t

end Anderson.Scheduling

