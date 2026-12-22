module

public import General.ConcreteTraceFinal
public import General.ConcreteComparisonSeedBounds
public import General.ConcreteContinuationInstalled

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial and one-step hypotheses for the induction on actual committed
states. The same constants are used at every stage, including the first. -/
noncomputable section
namespace Anderson.Scheduling
open Sweep AndersonAC S78 MeasureTheory Scales Split

namespace Recenter

def Rise {d m : ℕ} (p : Potential (Torus d m)) (E C c P t t' : ℝ)
    (old : Endpoint (Torus d m)) (r : Torus d m → ℂ) : Prop :=
  ∃ (k : ℕ) (b A : ℝ) (I : AssemblyInput d m k t' b r), I.C = C ∧ I.c = c ∧ I.P = P ∧
    Installed A t t' old (I.state 0) r ∧ Positioned p E t' (I.state (Fin.last k)) r

end Recenter

namespace Schedule.Replay
variable {A : Law} {d m : ℕ} {K g : ℝ} (W : Split A (rarity d))
variable (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

def Preparation (E cP CP cL CL C₀ C c P : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (states W T U J R m ω).pending = ∅ →
    (∀ x, ω ∉ J.event ((m,2),x)) →
    Seed E g cP CP cL CL C₀ (states W T U J R (startDepth g) ω) ∧
    ∀ j, startDepth g ≤ j → j < m → ∀ (old : Endpoint (Torus d m)) (r : Torus d m → ℂ),
    Positioned (states W T U J R j ω) E (level g j m) old r →
    InitialBounds d m (startDepth g) j (factor g) (cP/2) (2*CP) (cL/2) (2*CL) C₀ old r →
    (∀ i, cP/2 ≤ (r i).im ∧ ‖r i‖ ≤ 2*CP) →
    Recenter.Rise (states W T U J R (j+1) ω) E C c P (level g j m) (level g (j+1) m) old r

end Schedule.Replay
end Anderson.Scheduling
