module

public import General.ConcreteTraceInitial
public import General.TerminalState

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A stage endpoint on the actual live sites and potential. -/
noncomputable section
namespace Anderson.Sweep
open AndersonAC AndersonAC.S78

structure Positioned {d m : ℕ} (p : Potential (Torus d m)) (E t : ℝ)
    (s : Endpoint (Torus d m)) (r : Torus d m → ℂ) : Prop where
  active : s.active = p.live
  matrix : S45.restrict s.M s.active =
    SolS78.activeSchur (Potential.grid p.V - (E:ℂ) • 1) s.active
  damped : IsDampedEndpoint s r t

end Anderson.Sweep
