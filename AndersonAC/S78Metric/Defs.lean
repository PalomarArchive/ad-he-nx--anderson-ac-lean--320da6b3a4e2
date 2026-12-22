module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import AndersonAC.MathImports

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Modified to import only the Mathlib modules needed here.

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
set_option autoImplicit false
noncomputable section
namespace AndersonAC.SolS78

/-- Path cost used in `AndersonAC.S78`, defined here without importing its
statement module. -/
def pathCost {ι : Type} (T : Finset ι) (xs : List ι) : ℕ := by
  classical
  exact ((xs.zip xs.tail).map fun e => if e.1 ∈ T ∨ e.2 ∈ T then 0 else 1).sum

/-- Terminal distance defined from the path cost. -/
def terminalDistance {ι : Type} (G : SimpleGraph ι) (T : Finset ι) (u v : ι) : ℝ :=
  ((sInf {n : ℕ | ∃ xs : List ι, xs.IsChain G.Adj ∧ xs.head? = some u ∧
    xs.getLast? = some v ∧ pathCost T xs = n} : ℕ) : ℝ)

end AndersonAC.SolS78
