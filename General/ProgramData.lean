module

public import General.BatchPlan
public import General.CellJobs
public import General.LastLag

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A continuation specified by concrete events, branchwise physical
scores, the potential updates and a final diagonal test. The timeline,
slots, stage transition and the final budget follow from these data. -/
noncomputable section
namespace Anderson.Scheduling.Schedule
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History Sweep

variable {P : Law} {d m : ℕ} {H g Ch : ℝ} (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j H) (U : Anchors d m g)

def flags (J : Journal d m) :=
  occurrence U T (J.process g) (J.link g) (index d m)

set_option maxHeartbeats 1500000 in
structure Program (Ch : ℝ) where
  J : Journal d m
  cells : ∀ i, J.cells W g H i
  states : States d m
  first : ∀ ω, states (startDepth g) ω = firstState T ω
  visible : ∀ j x, MeasurableSet {ω | x ∈ (states j ω).pending}
  actions : ∀ j, startDepth g ≤ j → j < m → ∀ ω,
    BatchStep W (flags T U J) ω j (states j ω) (states (j+1) ω) g Ch
  ordinary : ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∀ j, ∀ h : startDepth g ≤ j, ∀ h' : j < m, (actions j h h' ω).actual

end Anderson.Scheduling.Schedule
