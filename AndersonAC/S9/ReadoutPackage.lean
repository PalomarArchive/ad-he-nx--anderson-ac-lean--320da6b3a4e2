module

public import AndersonAC.S9Inf.AllSitesProof
public import AndersonAC.S9Basis.Join
public import AndersonAC.S9Kern.CompactMomentKernel
public import AndersonAC.Blueprint.Interfaces
public import AndersonAC.Density

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu’s anderson-ac-lean4 (Apache-2.0).
The site distribution is a parameter. See Attribution/CHANGES.md. -/
variable [siteLaw : OAI.Anderson.SiteLaw]


noncomputable section

open MeasureTheory Filter OAI.Anderson
open scoped Topology ENNReal

namespace AndersonAC.SolS9

noncomputable def resolvedAnderson (S : AndersonAC.Blueprint.SpectralInput)
    (d : ℕ) (coupling : ℝ) : AndersonAC.S9.ResolvedAnderson d coupling where
  resolved ω := (S d (hamiltonian coupling ω)
    (hamiltonian_isSelfAdjoint coupling ω)).some
  measure_measurable x A hA :=
    BasisMeasureMeasurableJoin_proof CompactMomentKernelInput_proof d coupling
      (fun ω => (S d (hamiltonian coupling ω)
        (hamiltonian_isSelfAdjoint coupling ω)).some.spectral) x A hA

open AndersonAC.S9 AndersonAC.SolS9Inf

theorem all_sites_positive_general (d : ℕ) (hd : 3 ≤ d) (coupling : ℝ) (hcoupling : 0 < coupling)
    (I : Set ℝ) (hI : MeasurableSet I) (R : ResolvedAnderson d coupling) (B : BoundaryTheory)
    (hcertificate : halfProbabilityCertificates d coupling I) :
    ∀ᵐ E ∂volume.restrict I,
      ∀ᵐ ω ∂boxLaw d, allSitesPositive coupling E ω := by
  obtain ⟨bounds, η, hη, hcert⟩ := hcertificate
  let ε := min 1 (columnConstant bounds * averagingScale coupling / 64)
  have hε : 0 < ε := lt_min (by norm_num)
    (div_pos (mul_pos (columnConstant_pos_proof bounds) (averagingScale_pos hcoupling)) (by norm_num))
  have hinfinite (E : ℝ) (hE : E ∈ I) :
      columnConstant bounds / 8 ≤ liminf (fun m => ∫ ω,
        truncatedReadout bounds ε (diagonalGreen coupling ω 0
          ((E : ℂ) + η m * Complex.I)).im ∂boxLaw d) atTop := by
    apply infinite_root_readout_proof d hd coupling E ε bounds η hη hε
    filter_upwards [hcert E hE] with m hm
    exact finite_root_readout_proof d m coupling E (η m) ε hcoupling (hη.1 m)
      bounds hε le_rfl hm
  have hroot : ∀ᵐ E ∂volume.restrict I,
      0 < boxLaw d {ω | positiveScalarBoundary coupling E 0 ω} := by
    filter_upwards [ae_restrict_mem hI,
      ae_restrict_of_ae (s := I) (boundaryGood_ae_energy coupling R.resolved B)]
      with E hE hgood
    exact boundary_positive_probability_proof d coupling E ε bounds η hη hε
      (hgood.mono (fun ω hω => hω.1 0)) (hinfinite E hE)
  exact all_sites_positive_ae_energy_of_root_probability (by omega) coupling hcoupling
    R.resolved B I hroot


end AndersonAC.SolS9

