module

public import General.ConcreteComparisonEntry
public import AndersonAC.AgentS78.StageStep

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Input and output for the diagonal reset at any scale, including the
preliminary one. The output bounds match the last part of the stage
transition and preserve the physical matrix.
-/
noncomputable section
namespace Anderson.Scheduling.Recenter
open AndersonAC AgentS78 S78

variable {d m : ℕ}

def blockState (s : Endpoint (Torus d m)) (r : Torus d m → ℂ) : S45.State s.active :=
  ⟨S45.restrict s.g s.active, fun i => r i.val⟩

structure Frozen (A t : ℝ) (s : Endpoint (Torus d m)) (r : Torus d m → ℂ) : Prop where
  damped : IsDampedEndpoint s r t
  nonempty : s.active.Nonempty
  broad : ∀ i ∈ s.active, ‖r i‖ ≤ A ∧ 1/A ≤ (r i).im
  lag : ∀ i ∈ s.active, ‖s.g i i - r i‖ ≤ t ^ (0.36 * S78.delta)
  norm : Kn s t < 1 / 2
  rows : ∀ i ∈ s.active, rowFour (normalizedInverse s t) i < 0.8 * t ^ (1 + S78.delta)
  resolvent : S45.rowNorm ((blockState s r).P t) ≤ 4 * A * S45.logFactor t
  kernel : constantKernel s.active (endpointEnergy s r t)

structure Repaired (C t : ℝ) (s : Endpoint (Torus d m)) (r : Torus d m → ℂ)
    (s' : Endpoint (Torus d m)) (r' : Torus d m → ℂ) : Prop where
  active : s'.active = s.active
  matrix : s'.M = s.M
  damped : IsDampedEndpoint s' r' t
  fixed : ∀ i ∈ s'.active, s'.g i i = r' i
  rows : ∀ i, rowFour (normalizedInverse s' t) i ≤ t ^ (1 + S78.delta)
  kernel : constantKernel s'.active (endpointEnergy s' r' t)
  r_close : ‖r' - r‖ ≤ t ^ (0.35 * S78.delta)
  new_K : Kn s' t ≤ Kn s t + C * t ^ (0.35 * S78.delta)
  new_inv : ∀ y, neutral s'.active y →
    (1 + C * t ^ (0.35 * S78.delta))⁻¹ * Xof s r t y ≤ Xof s' r' t y ∧
    Xof s' r' t y ≤ (1 - C * t ^ (0.35 * S78.delta))⁻¹ * Xof s r t y

def ResetFor (d m : ℕ) (A C t : ℝ) : Prop :=
  ∀ (s : Endpoint (Torus d m)) (r : Torus d m → ℂ),
    Frozen A t s r → ∃ s' r', Repaired C t s r s' r'

end Anderson.Scheduling.Recenter
