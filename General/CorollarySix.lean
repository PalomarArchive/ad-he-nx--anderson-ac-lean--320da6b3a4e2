module

public import General.UniformFinite
public import General.UniformIndependent

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Section 7. Both bounds are fixed before the choice of the law. -/
namespace Anderson

/-- Corollary 6. The same positive coupling threshold works for every
law in the prescribed support and density class. -/
theorem corollary_six {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) :
    CorollarySix e₂ :=
  corollary_six_of_uniformFive he.1 (uniform_five he)

/-- The same result in terms of the site density, arbitrary independent
realizations and the coordinate formula for the operator. -/
theorem uniform_weak_disorder {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) :
    AndersonChallenge.UniformWeakDisorder e₂ :=
  (corollary_six he).independent he.1

end Anderson
