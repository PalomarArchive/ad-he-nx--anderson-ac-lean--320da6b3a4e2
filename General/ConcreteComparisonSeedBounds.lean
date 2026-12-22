module

public import General.ConcreteComparisonFrozen
public import General.ConcreteTraceInitial
public import General.FirstState

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial conditions for the first ordinary sweep and all later
iterations. The normalization is compatible with the prefix induction. -/
noncomputable section
namespace Anderson.Scheduling
open Sweep AndersonAC OAI.Anderson

def Seed {d m : ℕ} (E g cP CP cL CL C₀ : ℝ) (s : Potential (Torus d m)) : Prop :=
  ∃ (x : S78.Endpoint (Torus d m)) (r : Torus d m → ℂ),
    x.active = s.live ∧
    S45.restrict x.M x.active =
      SolS78.activeSchur (Potential.grid s.V - (E : ℂ) • 1) x.active ∧
    S78.IsDampedEndpoint x r (initial g m) ∧
    InitialBounds d m (startDepth g) (startDepth g) (Scales.factor g) cP CP cL CL C₀ x r ∧
    AgentS78.Kn x (initial g m) ≤ 1 / 4

end Anderson.Scheduling
