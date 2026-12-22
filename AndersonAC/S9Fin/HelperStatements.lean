module

public import AndersonAC.S9Fin.Core
public import AndersonAC.Density

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu’s anderson-ac-lean4 (Apache-2.0).
The site distribution is a parameter. See Attribution/CHANGES.md. -/
variable [siteLaw : OAI.Anderson.SiteLaw]


noncomputable section
open MeasureTheory OAI.Anderson

namespace AndersonAC.SolS9

/-- Independent diffuse diagonal coordinates make every fixed finite matrix invertible
almost surely. A coordinate induction/Fubini proof suffices; no adaptive selection. -/
def DiagonalInvertibilityStatement : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (K : Matrix n n ℂ)
    (coupling : ℝ), 0 < coupling →
    ∀ᵐ ω : n → SingleSite ∂Measure.pi (fun _ : n => boxSite),
      IsUnit (K + (coupling : ℂ) • Matrix.diagonal (fun i => ((ω i : ℝ) : ℂ)))

end AndersonAC.SolS9
