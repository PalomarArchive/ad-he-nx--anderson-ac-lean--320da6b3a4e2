module

-- Adapted from JoinsProof by Yao Xu. The tables for each family are separate from reindexing.
public import AndersonAC.S45.TableForms
public import AndersonAC.S45.TableEstimates
public import AndersonAC.S45.FormDualityProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

namespace AndersonAC.AgentS45

open AndersonAC.S45

theorem incrementPullback_holds : IncrementPullbackStmt :=
  fun {P H} _ _ _ _ S L B D W Wstar C σ hC hσ hL hneutral hD hB hdual hstack =>
    @increment_pullback_proof P H _ _ _ _ S L B D W Wstar C σ hC hσ hL hneutral hD hB hdual
      hstack


end AndersonAC.AgentS45
