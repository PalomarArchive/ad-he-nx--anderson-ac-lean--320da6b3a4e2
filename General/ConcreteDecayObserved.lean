module

public import General.ConcreteDecayHistory
public import General.ConcreteComparisonInput
public import General.ConcreteContinuationVisible

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The inspected set and the fail bit of a realized clearing branch
are observable using only the coordinates in the footprint. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Rescue
open MeasureTheory Scales Split AndersonAC AndersonAC.S78
open scoped Classical

variable {P : Law} {d m j n : ℕ} {g c K : ℝ} (W : Split P (rarity d))
  {U A' : Sites d m} {qlag : ℝ → ℝ}

theorem Branch.observed (X : Branch U A' g c K j n qlag) (w : Window d m j g c K)
    {q : (X.input W w).trial} (h : (X.input W w).Realizes q)
    (I F : Sites d m) (hsub : I ⊆ F) (f : Bool) :
    MeasurableSet[info g (n+1) (liveAccess g (j+1) (U \ F) A')]
      {ω | Metric.edits q (q.stop ω) ω = I ∧ (q.outcome ω = .fail ↔ f = true)} := by
  refine h.observed I F hsub f (clear_known U A' F g (j+1) n) ?_
  intro x hx
  exact info.read_seed x.val (W.reveal.clearing_input g (j+1-startDepth g)).measurable
    (fun _ hs => False.elim ((Finset.mem_sdiff.mp hs.1).2 hx))

end Anderson.Scheduling.Schedule.Replay.Rescue
