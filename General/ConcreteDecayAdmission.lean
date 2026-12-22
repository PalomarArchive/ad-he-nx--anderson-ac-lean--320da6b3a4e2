module

public import General.ConcreteDecayRoute
public import General.ConcreteContinuationMatches

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Data at the beginning of a clearing lane and the link to the
successful inspection justifying a single actual Schur update. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT Sweep
open scoped Classical

variable {d m : ℕ}

structure Admission (sw : Endpoint (Torus d m)) (r : Torus d m → ℂ) (t b C c : ℝ) : Prop where
  initialComparison : ∀ f,
    c * spatialEnergy (nnGraph d m) sw.active b f ≤ endpointEnergy sw r t f ∧
    endpointEnergy sw r t f ≤ C * spatialEnergy (nnGraph d m) sw.active b f
  initialRows : ∀ i, rowFour (normalizedInverse sw t) i ≤ 0.7 * t ^ (1 + S78.delta)
  initialLag : ∀ i ∈ sw.active, ‖sw.g i i - r i‖ ≤ C * t ^ (0.42 * S78.delta)

def Linked (ω : Sample d m) (p p' : Potential (Torus d m)) (t : ℝ)
    (r : Torus d m → ℂ) (s : Endpoint (Torus d m)) : Prop :=
  ∃ (U : Sites d m) (B : Finset U) (v : Sample d m → U → ℂ)
    (G : Sample d m → Matrix U U ℂ) (order : U ≃ Fin (Fintype.card U))
    (q : S6.StoppedTrial (Ω := Sample d m) B t v G order),
    HeatChange.Matches q ω p p' s r

end Anderson.Scheduling.Schedule.Replay.Metric
