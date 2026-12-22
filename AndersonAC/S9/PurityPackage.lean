module

public import AndersonAC.S9.SitePurity
public import AndersonAC.S9.SpectrumReadout
public import AndersonAC.S9.ReadoutPackage
public import AndersonAC.S9.Basis
public import AndersonAC.Density

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu’s anderson-ac-lean4 (Apache-2.0).
The site distribution is a parameter. See Attribution/CHANGES.md. -/
variable [siteLaw : OAI.Anderson.SiteLaw]


noncomputable section
open MeasureTheory Filter OAI.Anderson
open scoped Topology ENNReal

namespace AndersonAC.Blueprint.Packages

open AndersonAC.SolS9 AndersonAC.SolS9Inf

theorem bounded_purity (spectral : SpectralInput) (B : BoundaryInput) (d : ℕ)
    (coupling : ℝ) (hc : 0 < coupling) (I : Set ℝ) (hI : IsOpen I) (hn : I.Nonempty)
    (hpositive : ∀ᵐ E ∂volume.restrict I,
      ∀ᵐ ω ∂boxLaw d, AndersonAC.S9.allSitesPositive coupling E ω) :
    ∀ᵐ ω ∂boxLaw d, ACRegion (hamiltonian coupling ω) I := by
  let R := resolvedAnderson spectral d coupling
  have hsite : ∀ᵐ ω ∂boxLaw d, ∀ x : Site d,
      ((R.resolved ω).spectral.vectorMeasure (siteVector x)).restrict I ≪ volume := by
    apply ae_all_iff.mpr
    intro x
    exact site_purity_of_positive coupling hc R B I hI.measurableSet x
      (hpositive.mono fun E hE => hE.mono fun ω hω => hω x)
  have hroot : ∀ᵐ ω ∂boxLaw d, ∀ᵐ E ∂volume.restrict I,
      positiveBoundary (diagonalGreen coupling ω 0) E := by
    apply (Measure.ae_ae_comm
      (scalarGreen_boundary_joint_measurable_of_potential potentialStrongContinuity_proof
        coupling 0 0).2.1).mpr
    exact hpositive.mono fun E hE => hE.mono fun ω hω => hω 0
  filter_upwards [hsite, hroot] with ω hω hωroot
  apply (acRegion_iff _ hI.measurableSet).mpr
  refine ⟨?_, (R.resolved ω).spectral,
    basis_ac_implies_purelyACOn _ I hI.measurableSet hω, ?_⟩
  · exact positive_boundary_spectrum _ (hamiltonian_isSelfAdjoint coupling ω)
      (siteVector 0) I hI hωroot
  · let μ := (R.resolved ω).spectral.vectorMeasure (siteVector 0)
    letI : IsFiniteMeasure μ := (R.resolved ω).spectral.finite_vectorMeasure _
    have hpμ : ∀ᵐ E ∂volume.restrict I, positiveBoundary (borelTransform μ) E := by
      filter_upwards [hωroot] with E hE
      obtain ⟨w, hw, hwpos⟩ := hE
      refine ⟨w, hw.congr' ?_, hwpos⟩
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact (R.resolved ω).resolvent_eq _ _ (by simpa using hη)
    have hmass := positive_boundary_mass μ I hI hn hpμ
    intro hz
    have hzero : μ I = 0 := by
      rw [(R.resolved ω).spectral.vectorMeasure_apply _ I hI.measurableSet, hz]
      simp
    rw [hzero] at hmass
    exact lt_irrefl _ hmass


end AndersonAC.Blueprint.Packages
