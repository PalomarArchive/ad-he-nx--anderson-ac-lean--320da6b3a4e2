module

public import General.StagePlan

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Continuation of an already chosen preliminary sweep. Its scores,
admissibility and initial tile representatives are supplied by the
preliminary construction, independently of the later jobs. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History

variable {P : Law} {d m : ℕ} {H g Ch : ℝ} (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j H) (U : Anchors d m g)

structure Continuation (Ch : ℝ) where
  later : BirthProcess (Sample d m)
  link : blocks d m g (count d m g) ≤ later.history 0
  jobs : Jobs W H g later
  index : BirthLabel (Torus d m) ↪ ℕ
  scale : ∀ a, later.scale (index a) = a.scale
  states : States d m
  first : ∀ ω, states (startDepth g) ω = firstState T ω
  visible : ∀ j x, MeasurableSet {ω | x ∈ (states j ω).pending}
  phases : ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∀ j, startDepth g ≤ j → j < m →
      Nonempty (Potential.Phase W g ω.2 j m (states j ω) (states (j+1) ω))
  transition : ∀ j, startDepth g ≤ j → j < m → ∀ x ω, x ∈ (states (j+1) ω).pending →
    freshMark Ch (occurrence U T later link index) (j+1) x ω ∨
    (x ∈ (states j ω).pending ∧
      (startDepth g < j → clearingScheduled (j+1) m → cluster Ch (snapshot states g) (j+1) x ω))


namespace Continuation
variable {W T U}

def stages (R : Continuation W T U Ch) (ha : ∀ j, (T j).Admissible) : Stages W H Ch g m where
  scores := T
  admissible := ha
  anchors := U
  later := R.later
  link := R.link
  jobs := R.jobs
  index := R.index
  scale := R.scale
  states := R.states
  first := R.first
  visible := R.visible
  phases := R.phases
  transition := R.transition

end Continuation
end Anderson.Scheduling
