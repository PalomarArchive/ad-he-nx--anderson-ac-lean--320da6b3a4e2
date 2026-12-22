module

public import General.IndependentStatement
public import General.Complete

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Relate the product-space conclusion to the direct formulation in
terms of independent random variables and moments. Every scalar measure
is identified with the corresponding vector measure of the spectral
resolution, so uniqueness and the restricted AC statement hold together.
-/
noncomputable section
namespace Anderson
open MeasureTheory ProbabilityTheory Set AndersonChallenge
open scoped ENNReal
set_option maxHeartbeats 1800000

theorem law_of_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂μ, x ∈ K)
    (hd : ∃ f : ℝ → ℝ≥0∞, μ = volume.withDensity f ∧
      ∃ B : ℝ, ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal B) :
    ∃ P : Law, P.μ = μ := by
  obtain ⟨K,hK,hs⟩ := hs
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id' (X := ℝ)).continuousOn
  obtain ⟨f,hm,B,hB⟩ := hd
  refine ⟨⟨μ,inferInstance,max R 1,by positivity,?_,max B 1,by positivity,?_⟩,rfl⟩
  · filter_upwards [hs] with x hx
    simpa only [Real.norm_eq_abs] using (hR x hx).trans (le_max_left R 1)
  · rw [hm,← withDensity_const]
    apply withDensity_mono
    filter_upwards [hB] with x hx
    exact hx.trans (ENNReal.ofReal_le_ofReal (le_max_left B 1))

theorem iid_preserving {d : ℕ} (P : Law) {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (V : Site d → Ω → ℝ)
    (hm : ∀ i, Measurable (V i)) (hi : iIndepFun V ρ) (hl : ∀ i, ρ.map (V i) = P.μ) :
    MeasurePreserving (fun ω i => V i ω) ρ (P.iid d) := by
  refine ⟨Measurable.of_eval hm,?_⟩
  rw [hi.map_fun_eq_infinitePi_map hm]
  simp only [Law.iid,hl]

theorem Band.moment_conclusions {d : ℕ} {a b : ℝ} {T : Operator d}
    (h : Band T a b) (hT : IsSelfAdjoint T) :
    (∀ v, ∃! ν, IsSpectralMeasure T v ν) ∧
    (∀ v ν, IsSpectralMeasure T v ν → ν.restrict (Ioo a b) ≪ volume) ∧
    (∃ v, v ≠ 0 ∧ ∃ ν, IsSpectralMeasure T v ν ∧ ν ≪ volume) ∧
    (∃ ν, IsSpectralMeasure T (delta 0) ν ∧ Charges ν (Ioo a b)) := by
  let R := AndersonAC.Spectral.spectralResolution T hT
  have eq (v : State d) (ν : Measure ℝ) (hv : IsSpectralMeasure T v ν) :
      ν = R.vectorMeasure v :=
    AndersonAC.LunaBridge.spectralMeasure_eq_vectorMeasure R v hv
  refine ⟨fun v => ⟨R.vectorMeasure v,(resolution_spec hT R v).moments hT,eq v⟩,?_,?_,?_⟩
  · intro v ν hv
    rw [eq v ν hv]
    exact h.pure _ _ (resolution_spec hT R v)
  · obtain ⟨_,v,hv,ν,hν,hac⟩ := h.hasAC hT
    exact ⟨v,hv,ν,hν.moments hT,hac⟩
  · obtain ⟨ν,hν,hc⟩ := h.origin
    exact ⟨ν,hν.moments hT,hc⟩

theorem weak_disorder : AndersonChallenge.WeakDisorder := by
  intro d hd μ hμ hs hρ
  obtain ⟨P,rfl⟩ := law_of_density μ hs hρ
  obtain ⟨c,hc,h⟩ := ac_interval (e₂ := 1/200) (by constructor <;> norm_num) d hd P
  refine ⟨c,hc,fun g hg hgc =>
    ⟨_,_,edges_ordered d (e₂ := 1/200) (by norm_num) (g * P.mean),?_⟩⟩
  intro Ω mΩ ρ hprob V hm hi hl
  have hp := iid_preserving P ρ V hm hi hl
  have hband := hp.quasiMeasurePreserving.ae (h g hg hgc)
  have he := hp.quasiMeasurePreserving.ae (H_ae_formula P g d)
  filter_upwards [hband,he] with ω hb heq
  let T := H P g (fun i => V i ω)
  refine ⟨⟨T,heq⟩,?_⟩
  intro A hA
  have hAT : A = T := by
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext x
    exact (hA u x).trans (heq u x).symm
  subst A
  exact ⟨H_selfAdjoint P g _,hb.spectrum_mem,hb.moment_conclusions (H_selfAdjoint P g _)⟩

end Anderson
