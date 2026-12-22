module

public import General

/-!
The comparison for Theorem 1 uses the exact interval supplied by Corollary 6
after fixing a support bound and a density bound for the given law. The other
statements use the corresponding archived results directly.
-/

@[expose] public section
noncomputable section
namespace AndersonPalomar
open MeasureTheory ProbabilityTheory Set Filter Topology
open AndersonChallenge Anderson OAI.Anderson AndersonAC
open scoped ENNReal Classical

/-- Theorem 1 for a fixed compactly supported law with bounded density.
The support and density bounds may depend on the law. -/
theorem translated_interval {e₂ : ℝ} (he : e₂ ∈ Ioo (0 : ℝ) (1 / 100))
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∃ R : ℝ, 0 < R ∧ ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (hb : ∃ B : ℝ, 0 < B ∧ ∃ f : ℝ → ℝ≥0∞, μ = volume.withDensity f ∧
      ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal B) :
    ∃ c : ℝ, 0 < c ∧
    ∀ g : ℝ, 0 < g → g < c →
      let shift := g * ∫ s, s ∂μ
      let a := (if d = 3 then -6 + e₂ / 2 else -2 * (d : ℝ) + 1 / 200) + shift
      let b := (if d = 3 then -6 + e₂ else -2 * (d : ℝ) + 1 / 100) + shift
      a < b ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
          (V : (Fin d → ℤ) → Ω → ℝ), (∀ n, Measurable (V n)) → iIndepFun V ρ →
          (∀ n, ρ.map (V n) = μ) →
          ∀ᵐ ω ∂ρ, (∃ T, IsAndersonOperator (fun n => g * V n ω) T) ∧
            ∀ T, IsAndersonOperator (fun n => g * V n ω) T →
              IsSelfAdjoint T ∧
              (∀ E ∈ Ioo a b, (E : ℂ) ∈ spectrum ℂ T) ∧
              (∀ v, ∃! ν, IsSpectralMeasure T v ν) ∧
              (∀ v ν, IsSpectralMeasure T v ν → ν.restrict (Ioo a b) ≪ volume) ∧
              (∃ v, v ≠ 0 ∧ ∃ ν, IsSpectralMeasure T v ν ∧ ν ≪ volume) ∧
              (∃ ν, IsSpectralMeasure T (lp.single 2 0 1) ν ∧
                ∀ l r : ℝ, l < r → Ioo l r ⊆ Ioo a b → 0 < ν (Ioo l r)) := by
  obtain ⟨R, hR, hsupport⟩ := hs
  obtain ⟨B, hB, hdensity⟩ := hb
  obtain ⟨c, hc, h⟩ := Anderson.uniform_weak_disorder he d hd R B hR hB
  exact ⟨c, hc, h μ hsupport hdensity⟩

/-- Theorem 1 with a compact support witness and an existential interval.
The conclusion includes a nonzero vector with globally AC spectral measure. -/
theorem weak_disorder : AndersonChallenge.WeakDisorder := by
  exact Anderson.weak_disorder

/-- The certificate event is measurable at every finite scale, for either sign of hopping. -/
theorem measurable_event (positive : Bool) (d m : ℕ) (g E η : ℝ)
    (b : S9.CertificateBounds) : MeasurableSet
      {ω : OAI.Anderson.Torus d m → ℝ |
        S9.matrixCertificate (Anderson.Raw.periodic positive g ω) E η b} := by
  exact Anderson.Raw.measurable_event positive d m g E η b

/-- Proposition 5. The same bounds work throughout the energy window. -/
theorem raw_proposition_five {e₂ : ℝ} (he : e₂ ∈ Ioo (0 : ℝ) (1 / 100)) :
    Anderson.RawPropositionFive e₂ := by
  exact Anderson.raw_proposition_five he

/-- The last sentence of Proposition 5. The first sufficient scale may depend on E. -/
theorem raw_eventual_half {e₂ : ℝ} (he : e₂ ∈ Ioo (0 : ℝ) (1 / 100)) :
    ∀ d : ℕ, 3 ≤ d → ∀ P : Anderson.Law, P.mean = 0 → P.variance = 1 →
      ∃ c ∈ Ioc (0 : ℝ) (1 / 2), ∀ g : ℝ, 0 < g → g < c →
        ∃ b : S9.CertificateBounds, ∀ E ∈ OAI.Anderson.energyWindow d e₂,
          ∃ m₀ : ℕ, ∀ m ≥ m₀, 1 / 2 ≤ Anderson.Raw.probability true P d g E b m := by
  exact Anderson.raw_eventual_half he

/-- Corollary 6. One coupling threshold is chosen before the site law,
the realization and the probability space. -/
theorem uniform_weak_disorder {e₂ : ℝ} (he : e₂ ∈ Ioo (0 : ℝ) (1 / 100)) :
    AndersonChallenge.UniformWeakDisorder e₂ := by
  exact Anderson.uniform_weak_disorder he

end AndersonPalomar
