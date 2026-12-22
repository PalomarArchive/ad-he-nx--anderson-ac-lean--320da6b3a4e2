module

public import General.ConcreteProgramParity

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Proposition 5 for independent site variables with the original standardized
law. Once the coupling is fixed, one set of certificate bounds works throughout
the energy window. The convergence in volume is pointwise in the energy. -/
noncomputable section
namespace Anderson
open MeasureTheory Set OAI.Anderson AndersonAC Filter Topology
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

namespace Raw

def probability (positive : Bool) (P : Law) (d : ℕ) (g E : ℝ)
    (b : S9.CertificateBounds) (m : ℕ) : ℝ :=
  (Measure.pi (fun _ : Torus d m => P.μ)).real
    {ω | S9.matrixCertificate (periodic positive g ω) E (height g m) b}

/-- One fixed threshold before the energy window and a single tuple
of certificate bounds valid on the whole window. -/
def Version (positive : Bool) (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∃ c ∈ Ioc (0:ℝ) (1/2), ∀ g : ℝ, 0 < g → g < c →
      ∃ b : S9.CertificateBounds, ∀ E ∈ energyWindow d e₂,
        Tendsto (probability positive P d g E b) atTop (𝓝 1)

theorem pack_finite (P : Law) (d m : ℕ) :
    MeasurePreserving (fun ω : Torus d m → ℝ => fun i => P.pack (ω i))
      (Measure.pi (fun _ => P.μ)) (@boxTorusLaw P.boxed d m) := by
  refine ⟨Measurable.of_eval (fun i => P.pack_meas.comp (measurable_pi_apply i)),?_⟩
  exact Measure.pi_map_pi (μ := fun _ : Torus d m => P.μ) (f := fun _ => P.pack)
    (fun _ => P.pack_meas.aemeasurable)

theorem pack_matrix (P : Law) (d m : ℕ) (g : ℝ) :
    ∀ᵐ ω ∂Measure.pi (fun _ : Torus d m => P.μ),
      periodicHamiltonian (g * P.R) (fun i => P.pack (ω i)) = periodic false g ω := by
  have hs : ∀ᵐ ω ∂Measure.pi (fun _ : Torus d m => P.μ), ∀ i, |ω i| ≤ P.R :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Torus d m => P.μ) i
      ).quasiMeasurePreserving.ae (p := fun x => |x| ≤ P.R) P.support
  filter_upwards [hs] with ω hω
  ext i k
  have he : g * P.R * (P.pack (ω i) : ℝ) = g * ω i := by
    rw [P.pack_val (hω i),Law.rescale]
    have := P.Rpos
    field_simp
  simp only [periodicHamiltonian,periodic,hopping,Bool.false_eq_true,ite_false,← Complex.ofReal_mul,he]

theorem probability_negative (P : Law) (d m : ℕ) (g E : ℝ) (b : S9.CertificateBounds) :
    probability false P d g E b m = certificateProbability P d g E b m := by
  have ht := pack_finite P d m
  have hs : MeasurableSet (S9.trueCertificateEvent d m (g * P.R) E (height g m) b) :=
    SolS9.trueCertificateEvent_measurable_proof _ _ _ _ _ _
  unfold certificateProbability
  rw [← ht.measureReal_preimage hs.nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [pack_matrix P d m g] with ω hω
  change S9.matrixCertificate (periodic false g ω) E (height g m) b =
    S9.matrixCertificate (periodicHamiltonian (g * P.R) fun i => P.pack (ω i)) E (height g m) b
  rw [hω]

theorem probability_agrees (positive : Bool) (P : Law) (d : ℕ) (g E : ℝ)
    (b : S9.CertificateBounds) :
    probability positive P d g E b =ᶠ[atTop] certificateProbability P d g E b := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  rw [← probability_negative]
  cases positive with
  | false => rfl
  | true =>
    apply measureReal_congr
    exact ae_of_all _ fun ω => propext (certificate_sign_iff hm g E (height g m) b ω)

theorem version_iff (positive : Bool) (e₂ : ℝ) : Version positive e₂ ↔ PropositionFive e₂ := by
  constructor
  · intro h d hd P hm hv
    obtain ⟨c,hc,h⟩ := h d hd P hm hv
    refine ⟨c,hc.1,fun g hg hs => ?_⟩
    obtain ⟨b,hb⟩ := h g hg hs
    exact ⟨b,fun E he => (hb E he).congr' (probability_agrees _ _ _ _ _ _)⟩
  · intro h d hd P hm hv
    obtain ⟨c,hc,h⟩ := h d hd P hm hv
    refine ⟨min c (1/2),⟨lt_min hc (by norm_num),min_le_right _ _⟩,fun g hg hs => ?_⟩
    obtain ⟨b,hb⟩ := h g hg (lt_min_iff.mp hs).1
    exact ⟨b,fun E he => (hb E he).congr' (probability_agrees _ _ _ _ _ _).symm⟩

theorem Version.half {positive : Bool} {e₂ : ℝ} (h : Version positive e₂) :
    ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
      ∃ c ∈ Ioc (0:ℝ) (1/2), ∀ g : ℝ, 0 < g → g < c →
        ∃ b : S9.CertificateBounds, ∀ E ∈ energyWindow d e₂,
          ∃ m₀ : ℕ, ∀ m ≥ m₀, 1/2 ≤ probability positive P d g E b m := by
  intro d hd P hm hv
  obtain ⟨c,hc,h⟩ := h d hd P hm hv
  refine ⟨c,hc,fun g hg hs => ?_⟩
  obtain ⟨b,hb⟩ := h g hg hs
  refine ⟨b,fun E he => eventually_atTop.1 ?_⟩
  exact (hb E he).eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))

end Raw

abbrev RawPropositionFive := Raw.Version true

theorem NumericalTrials.raw {e₂ : ℝ} (h : NumericalTrials e₂) : RawPropositionFive e₂ :=
  (Raw.version_iff _ _).mpr h.propositionFive

theorem NumericalTrials.rawNegative {e₂ : ℝ} (h : NumericalTrials e₂) : Raw.Version false e₂ :=
  (Raw.version_iff _ _).mpr h.propositionFive

end Anderson
