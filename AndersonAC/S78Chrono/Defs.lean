module

public import AndersonAC.MathImports

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Modified to import only the Mathlib modules needed here.

/-! The birth probabilities and filtration used in the chronological bound (§8).
`AndersonAC.S78.ChronologicalBridge` applies this bound to the birth process
of `AndersonAC.S78` by identifying the four fields of the two records. -/

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
set_option autoImplicit false
noncomputable section
namespace AndersonAC.SolS78

def birthBound (c : ℝ) (j : ℕ) : ℝ := Real.exp (-(4 : ℝ) ^ (c * (j : ℝ)))

structure BirthProcess (Ω : Type) [MeasurableSpace Ω] where
  history : Filtration ℕ ‹MeasurableSpace Ω›
  event : ℕ → Set Ω
  scale : ℕ → ℕ
  adapted : ∀ n, MeasurableSet[history (n + 1)] (event n)

end AndersonAC.SolS78
