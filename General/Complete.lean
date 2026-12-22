module

public import General.EveryTrial

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Weak disorder for the Anderson model with compactly supported bounded
site densities. All scales, stopping rules and probability spaces are
constructed in the imported modules. No finite-volume estimate is a
hypothesis of the main result.
-/
noncomputable section
namespace Anderson
open Scheduling.Schedule.Replay

/-- All the local choices exist for the actual iid field. -/
theorem ticket_branches (e₂ : ℝ) : TicketBranches e₂ :=
  every_trial.branches e₂

/-- Numerical trials for every energy parameter in the indicated range. -/
theorem numerical_trials {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) : NumericalTrials e₂ :=
  (ticket_branches e₂).numerical he

/-- The finite-volume probability estimate for standardized site laws. -/
theorem proposition_five {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) : PropositionFive e₂ :=
  (numerical_trials he).propositionFive

/-- The interval lies in the spectrum, all scalar spectral measures are
absolutely continuous on it, and the origin charges each open subinterval. -/
theorem ac_interval {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) : IntervalClaim e₂ :=
  (numerical_trials he).interval he.1

/-- In every dimension at least three, for every admissible law, all
sufficiently small positive couplings give an almost surely nonzero
absolutely continuous spectral component. -/
theorem tup0035 : TUP0035 :=
  (ac_interval (e₂ := 1/200) (by constructor <;> norm_num)).tup0035

end Anderson
