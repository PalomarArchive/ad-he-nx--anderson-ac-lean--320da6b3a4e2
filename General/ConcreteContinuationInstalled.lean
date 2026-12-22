module

public import General.ConcreteContinuationPackage

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The installed state is the incoming state of the clearing wave.
Its reference is still the old one. -/
noncomputable section
namespace Anderson.Sweep
open AndersonAC AndersonAC.S78 AndersonAC.AgentS78

variable {d m : ℕ}

structure Installed (C t t' : ℝ) (old sw : Endpoint (Torus d m)) (r : Torus d m → ℂ) : Prop where
  active : sw.active = old.active
  damped : IsDampedEndpoint sw r t'
  affine : ∀ y, neutral old.active y →
    (1 - 2 * t ^ (0.10 * S78.delta)) * stageTarget old r t t' old.active y ≤ Xof sw r t' y ∧
    Xof sw r t' y ≤ (1 + 2 * t ^ (0.10 * S78.delta)) * stageTarget old r t t' old.active y
  kernel : Kn sw t' ≤ Kn old t + t ^ (0.10 * S78.delta)
  norm : Kn sw t' ≤ 5/12
  constant : constantKernel sw.active (endpointEnergy sw r t')
  rows : ∀ i, rowFour (normalizedInverse sw t') i ≤ 0.7 * t' ^ (1 + S78.delta)
  lag : ∀ i ∈ sw.active, ‖sw.g i i - r i‖ ≤ (20 * (2*C)^3 * (4:ℝ)^S45.beta) *
    t' ^ (0.42 * S78.delta)

end Anderson.Sweep
