module

public import General.BatchStep
public import General.Continuation

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The stage construction takes the actual list of recorded actions.
Both the phase relation and pending-site transition are derived from
these actions and the snapshot policy. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History

variable {P : Law} {d m : ℕ} {H g Ch : ℝ} (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j H) (U : Anchors d m g)

set_option maxHeartbeats 1500000 in
structure BatchPlan (Ch : ℝ) where
  later : BirthProcess (Sample d m)
  link : blocks d m g (count d m g) ≤ later.history 0
  jobs : Jobs W H g later
  index : BirthLabel (Torus d m) ↪ ℕ
  scale : ∀ a, later.scale (index a) = a.scale
  states : States d m
  first : ∀ ω, states (startDepth g) ω = firstState T ω
  visible : ∀ j x, MeasurableSet {ω | x ∈ (states j ω).pending}
  actions : ∀ j, startDepth g ≤ j → j < m → ∀ ω,
    BatchStep W (occurrence U T later link index) ω j (states j ω) (states (j+1) ω) g Ch
  ordinary : ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∀ j, ∀ h : startDepth g ≤ j, ∀ h' : j < m, (actions j h h' ω).actual

end Anderson.Scheduling
