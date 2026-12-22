module

public import General.Identify
public import AndersonAC.S9.PurityPackage
public import AndersonAC.Spectral.SpectralProof
public import AndersonAC.BoundaryFinite.Package

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The infinite-volume argument for any boxed density. No regularity of that density
beyond domination is required. The only analytic hypothesis on the model is
the probability of a finite matrix event, for the actual product law.
-/
noncomputable section
namespace Anderson
open MeasureTheory Set Filter Topology
open OAI.Anderson AndersonAC AndersonAC.SolS9 AndersonAC.SolS9Inf
open scoped ENNReal

/-- A nonzero interval at each fixed energy implies mass on every smaller
open interval. We extract the full assertion on one common set of samples. -/
theorem readout [siteLaw : SiteLaw] (d : ℕ) (hd : 3 ≤ d) (g : ℝ) (hg : 0 < g)
    {a b : ℝ} (_hab : a < b) (hcert : S9.halfProbabilityCertificates d g (Ioo a b)) :
    ∀ᵐ ω ∂boxLaw d, ∃ S : SpectralResolution (hamiltonian g ω),
      S.purelyACOn (Ioo a b) ∧ Charges (S.vectorMeasure (delta 0)) (Ioo a b) := by
  let R := resolvedAnderson Blueprint.Packages.spectral d g
  have B := Blueprint.Packages.boundary
  have hpositive := all_sites_positive_general d hd g hg (Ioo a b) measurableSet_Ioo R B hcert
  have hsite : ∀ᵐ ω ∂boxLaw d, ∀ x : OAI.Anderson.Site d,
      ((R.resolved ω).spectral.vectorMeasure (siteVector x)).restrict (Ioo a b) ≪ volume := by
    apply ae_all_iff.mpr
    intro x
    exact site_purity_of_positive g hg R B _ measurableSet_Ioo x
      (hpositive.mono fun E hE => hE.mono fun ω hω => hω x)
  have hroot : ∀ᵐ ω ∂boxLaw d, ∀ᵐ E ∂volume.restrict (Ioo a b),
      positiveBoundary (Blueprint.diagonalGreen g ω 0) E := by
    apply (Measure.ae_ae_comm
      (scalarGreen_boundary_joint_measurable_of_potential potentialStrongContinuity_proof
        g 0 0).2.1).mpr
    exact hpositive.mono fun E hE => hE.mono fun ω hω => hω 0
  filter_upwards [hsite, hroot] with ω hs hp
  let S := (R.resolved ω).spectral
  let μ := S.vectorMeasure (siteVector 0)
  haveI : IsFiniteMeasure μ := S.finite_vectorMeasure _
  refine ⟨S, basis_ac_implies_purelyACOn _ _ measurableSet_Ioo hs, ?_⟩
  have hμ : ∀ᵐ E ∂volume.restrict (Ioo a b), positiveBoundary (borelTransform μ) E := by
    filter_upwards [hp] with E hE
    obtain ⟨w, hw, hwpos⟩ := hE
    refine ⟨w, hw.congr' ?_, hwpos⟩
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (R.resolved ω).resolvent_eq _ _ (by simpa using hη)
  intro l r hlr hsub
  exact positive_boundary_mass μ (Ioo l r) isOpen_Ioo (nonempty_Ioo.mpr hlr)
    (ae_restrict_of_ae_restrict_of_subset hsub hμ)

/-- This condition is purely finite-volume. Original input coordinates are
rescaled onto [-1,1], so their matrix coupling is g times the support radius. -/
def HalfCertificates (P : Law) (d : ℕ) (g : ℝ) (I : Set ℝ) : Prop :=
  letI : SiteLaw := P.boxed
  S9.halfProbabilityCertificates d (g * P.R) I

theorem band_of_halfCertificates (P : Law) (d : ℕ) (hd : 3 ≤ d) (g : ℝ) (hg : 0 < g)
    {a b : ℝ} (hab : a < b) (hc : HalfCertificates P d g (Ioo a b)) :
    ∀ᵐ ω ∂P.iid d, Band (H P g ω) a b := by
  letI : SiteLaw := P.boxed
  have hr := readout d hd (g * P.R) (mul_pos hg P.Rpos) hab hc
  filter_upwards [(P.pack_iid d).quasiMeasurePreserving.ae hr] with ω hω
  obtain ⟨S, hp, hm⟩ := hω
  exact band_from_resolution hab P g ω S hp hm

theorem window_eq (d : ℕ) (e₂ : ℝ) :
    energyWindow d e₂ = Ioo (leftEdge d e₂) (rightEdge d e₂) := by
  unfold energyWindow higherDimWindow leftEdge rightEdge
  split <;> rfl

def FiniteCriterion (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℝ, 0 < g → g < c →
      HalfCertificates P d g (energyWindow d e₂)

theorem restore_band {d : ℕ} (P : Law) (g a b : ℝ)
    (h : ∀ᵐ ω ∂P.standard.iid d, Band (H P.standard (g * P.sigma) ω) a b) :
    ∀ᵐ ω ∂P.iid d, Band (H P g ω) (a + g * P.mean) (b + g * P.mean) := by
  filter_upwards [(P.center_iid d).quasiMeasurePreserving.ae h, H_normalized P g d] with ω hb he
  rw [he]
  refine hb.shift (H_selfAdjoint _ _ _) _ ?_
  rw [← he]
  exact H_selfAdjoint _ _ _

theorem interval_of_finiteCriterion {e₂ : ℝ} (he : 0 < e₂) (h : FiniteCriterion e₂) :
    IntervalClaim e₂ := by
  intro d hd P
  obtain ⟨c, hc, hsmall⟩ := h d hd P.standard P.standard_mean P.standard_variance
  refine ⟨c / P.sigma, div_pos hc P.sigma_pos, fun g hg hgc => ?_⟩
  have hg' := mul_pos hg P.sigma_pos
  have Hc := hsmall _ hg' ((lt_div_iff₀ P.sigma_pos).mp hgc)
  rw [window_eq] at Hc
  have hI := edges_ordered d he 0
  simp only [add_zero] at hI
  exact restore_band P g _ _ (band_of_halfCertificates _ d hd _ hg' hI Hc)

theorem tup0035_of_finiteCriterion {e₂ : ℝ} (he : 0 < e₂) (h : FiniteCriterion e₂) :
    TUP0035 := (interval_of_finiteCriterion he h).tup0035

/-- Consequence of a common standardized threshold, as in Section 7.
Theorem uniform_five in General.UniformFinite provides that estimate. -/
theorem uniform_threshold {d : ℕ} {a b R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (laws : Set Law) (hbound : ∀ P ∈ laws, P.R ≤ R)
    (h : ∀ P ∈ laws, ∀ s : ℝ, 0 < s → s < c →
      ∀ᵐ ω ∂P.standard.iid d, Band (H P.standard s ω) a b) :
    0 < c / R ∧ ∀ P ∈ laws, ∀ g : ℝ, 0 < g → g < c / R →
      ∀ᵐ ω ∂P.iid d, Band (H P g ω) (a + g * P.mean) (b + g * P.mean) := by
  refine ⟨div_pos hc hR, fun P hP g hg hgc => restore_band P g a b ?_⟩
  refine h P hP _ (mul_pos hg P.sigma_pos) ?_
  exact (mul_le_mul_of_nonneg_left (P.sigma_le.trans (hbound _ hP)) hg.le).trans_lt
    ((lt_div_iff₀ hR).mp hgc)

end Anderson
