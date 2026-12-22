module

public import AndersonAC.S9Inf.Mismatch
public import AndersonAC.S9Inf.PotentialContinuous
public import AndersonAC.Density

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu’s anderson-ac-lean4 (Apache-2.0).
The site distribution is a parameter. See Attribution/CHANGES.md. -/
variable [siteLaw : OAI.Anderson.SiteLaw]


/-! Fixed-energy Anderson positivity mismatch theorem. -/

noncomputable section

open MeasureTheory OAI.Anderson

namespace AndersonAC.SolS9

open AndersonAC.SolS9Inf

theorem positivity_mismatch_null_proof
    (d : ℕ) (coupling E : ℝ) (hcoupling : 0 < coupling)
    (x y : Site d) (hxy : x ≠ y)
    (hadmissible : ∀ᵐ ω ∂boxLaw d,
      (∃ g : ℂ, hasBoundary (scalarGreen coupling ω x x) E g) ∧
      (∃ k : ℂ, hasBoundary (scalarGreen coupling ω y y) E k) ∧
      ∃ a : ℂ, hasBoundary (scalarGreen coupling ω x y) E a ∧ a ≠ 0) :
    boxLaw d {ω | positiveScalarBoundary coupling E x ω ∧
      zeroScalarBoundary coupling E y ω} = 0 :=
  positivity_mismatch_null_of_potential potentialStrongContinuity_proof
    d coupling E hcoupling x y hxy hadmissible

end AndersonAC.SolS9
