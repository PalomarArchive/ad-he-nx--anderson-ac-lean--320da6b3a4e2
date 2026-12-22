module

public import AndersonAC.S9Fin.PoissonDomination
public import AndersonAC.S9.HelperStatements

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Sharp Poisson domination for finite-volume spectral measures, expressed as
the generic `BoundedPoissonMeasureInput`. -/

namespace AndersonAC.SolS9

theorem boundedPoisson_from_finite : BoundedPoissonMeasureInput :=
  finitePoissonDomination_proof

end AndersonAC.SolS9
