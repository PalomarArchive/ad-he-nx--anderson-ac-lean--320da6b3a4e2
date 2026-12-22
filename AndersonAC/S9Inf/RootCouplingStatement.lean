module

public import AndersonAC.S9Inf.HelperStatements
public import AndersonAC.Density

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu’s anderson-ac-lean4 (Apache-2.0).
The site distribution is a parameter. See Attribution/CHANGES.md. -/
variable [siteLaw : OAI.Anderson.SiteLaw]


/-! law-construction helper for the finite/infinite comparison. -/

noncomputable section

open MeasureTheory OAI.Anderson

namespace AndersonAC.SolS9Inf

def RootCouplingLawStatement : Prop :=
  ∀ d m : ℕ, ∃ μ : Measure (TorusConfiguration d m × Configuration d),
    IsProbabilityMeasure μ ∧ μ.map Prod.fst = boxTorusLaw d m ∧
    μ.map Prod.snd = boxLaw d ∧
    ∀ᵐ p ∂μ, ∀ x : Site d,
      (∀ j : Fin d, |x j| ≤ ((sideLength m / 4 : ℕ) : ℤ)) →
        (p.1 (fun j => (x j : ZMod (sideLength m))) : ℝ) = potential p.2 x

end AndersonAC.SolS9Inf
