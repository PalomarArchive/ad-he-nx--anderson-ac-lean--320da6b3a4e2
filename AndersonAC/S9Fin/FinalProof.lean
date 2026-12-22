module

public import AndersonAC.S9Fin.PoissonDomination
public import AndersonAC.S9FiniteAvg.Finite
public import AndersonAC.S9Fin.FiniteComparisonProof
public import AndersonAC.S9Fin.RootReadout
public import AndersonAC.Density

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu’s anderson-ac-lean4 (Apache-2.0).
The site distribution is a parameter. See Attribution/CHANGES.md. -/
variable [siteLaw : OAI.Anderson.SiteLaw]


noncomputable section
open MeasureTheory OAI.Anderson AndersonAC.S9
open scoped ENNReal

namespace AndersonAC.SolS9

theorem finite_wegner_proof (d m : ℕ) (coupling E δ : ℝ) (hcoupling : 0 < coupling) (hδ : 0 ≤ δ)
    (hH : ∀ ω : TorusConfiguration d m, (periodicHamiltonian coupling ω).IsHermitian) :
    ∫ ω, (windowRank (periodicHamiltonian coupling ω) (hH ω) E δ : ℝ) ∂boxTorusLaw d m ≤
      (Fintype.card (Torus d m) : ℝ) * δ / averagingScale coupling := by
  exact finite_wegner_of_inputs windowRankMeasurable_proof finiteScalarAveraging_proof
    finitePoissonDomination_proof d m coupling E δ hcoupling hδ hH

theorem finite_root_readout_proof (d m : ℕ) (coupling E η ε : ℝ) (hcoupling : 0 < coupling) (hη : 0 < η)
    (b : CertificateBounds) (hε : 0 < ε)
    (hεsmall : ε ≤ min 1 (columnConstant b * averagingScale coupling / 64))
    (hcert : (1 / 2 : ℝ≥0∞) ≤ boxTorusLaw d m (trueCertificateEvent d m coupling E η b)) :
    columnConstant b / 8 ≤ ∫ ω, truncatedReadout b ε
      (scalarQ (periodicHamiltonian coupling ω) E η 0) ∂boxTorusLaw d m := by
  let hH : ∀ ω : TorusConfiguration d m, (periodicHamiltonian coupling ω).IsHermitian :=
    periodicHamiltonian_isHermitian_proof d m coupling
  have hεI : ε ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hε, hεsmall.trans (min_le_left _ _)⟩
  exact finite_root_readout_of_estimates d m coupling E η ε hcoupling hη b hε hεsmall hcert hH
    (finite_truncated_average_proof d m coupling E η ε hcoupling hη hεI b hH)
    (finite_wegner_proof d m coupling E (ε * η) hcoupling (mul_pos hε hη).le hH)

end AndersonAC.SolS9
