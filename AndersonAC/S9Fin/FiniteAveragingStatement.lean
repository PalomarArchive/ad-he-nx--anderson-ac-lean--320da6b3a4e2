module

public import AndersonAC.S9Fin.Core
public import AndersonAC.Density

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu’s anderson-ac-lean4 (Apache-2.0).
The site distribution is a parameter. See Attribution/CHANGES.md. -/
variable [siteLaw : OAI.Anderson.SiteLaw]


noncomputable section
open MeasureTheory OAI.Anderson AndersonAC.S9

namespace AndersonAC.SolS9

universe u

/-- Finite-height own-site averaging under the bounded-density product law.
The background Hermitian matrix is deterministic and may have a diagonal. -/
def FiniteScalarAveragingStatement : Prop :=
  ∀ (n : Type u) [Fintype n] [DecidableEq n]
    (K : Matrix n n ℂ) (hK : K.IsHermitian) (coupling E η : ℝ),
    0 < coupling → 0 < η → ∀ i : n,
      (∫ ω : n → SingleSite,
        scalarQ (K + (coupling : ℂ) • Matrix.diagonal (fun j => ((ω j : ℝ) : ℂ))) E η i
        ∂Measure.pi (fun _ : n => boxSite)) ≤ Real.pi / (2 * averagingScale coupling)

end AndersonAC.SolS9
