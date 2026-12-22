module

public import AndersonAC.S9Fin.Principal
public import AndersonAC.S9Diag.Diag
public import AndersonAC.Density

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu’s anderson-ac-lean4 (Apache-2.0).
The site distribution is a parameter. See Attribution/CHANGES.md. -/
variable [siteLaw : OAI.Anderson.SiteLaw]


noncomputable section
open MeasureTheory OAI.Anderson AndersonAC.S9

namespace AndersonAC.SolS9

theorem true_principal_invertible_ae_proof (d m : ℕ) (coupling E : ℝ) (hcoupling : 0 < coupling) :
    ∀ᵐ ω ∂boxTorusLaw d m, allPrincipalInvertible (periodicHamiltonian coupling ω) E :=
  true_principal_invertible_ae_of_diagonal diagonalInvertibility_proof d m coupling E hcoupling

end AndersonAC.SolS9
