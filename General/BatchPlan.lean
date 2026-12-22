module

public import General.BatchSpec

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History

variable {P : Law} {d m : ℕ} {H g Ch : ℝ} (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j H) (U : Anchors d m g)

set_option maxHeartbeats 1000000
variable {W T U}

def BatchPlan.continuation (R : BatchPlan W T U Ch) (hd : 1 ≤ d) (hc : 1 ≤ Ch) :
    Continuation W T U Ch where
  later := R.later
  link := R.link
  jobs := R.jobs
  index := R.index
  scale := R.scale
  states := R.states
  first := R.first
  visible := R.visible
  phases := by
    filter_upwards [R.ordinary] with ω ho
    exact fun j h h' => (R.actions j h h' ω).phase (ho j h h')
  transition := by
    intro j h h' x ω hp
    rcases (R.actions j h h' ω).transition hd hc hp with hf|⟨hs,hu⟩
    · exact Or.inl hf
    refine Or.inr ⟨hs,fun _ he => ?_⟩
    obtain ⟨S,hx,hsiz,hp',hnear⟩ := hu he
    exact ⟨S,hx,hsiz,fun y hy => ⟨by omega,by omega,hp' y hy⟩,hnear⟩

end Anderson.Scheduling
