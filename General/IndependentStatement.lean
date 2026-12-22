module

public import AndersonAC.Challenge
public import Mathlib.Probability.Independence.InfinitePi

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A second statement in the vocabulary of AndersonChallenge. The site
law is given by an essentially bounded density. The probability space
and the realization of the independent family are arbitrary. No part
of the multiscale construction occurs in the statement. -/
namespace AndersonChallenge
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The probability-one event is allowed to depend on the coupling.
Each operator that realizes the coordinate formula has a nonzero
absolutely continuous vector and an interval of pure AC spectrum.
Moments characterize the scalar spectral measures. -/
def WeakDisorder : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    (∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂μ, x ∈ K) →
    (∃ f : ℝ → ℝ≥0∞, μ = volume.withDensity f ∧
      ∃ B : ℝ, ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal B) →
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℝ, 0 < g → g < c →
      ∃ a b : ℝ, a < b ∧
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
                ∀ l r : ℝ, l < r → Ioo l r ⊆ Ioo a b → 0 < ν (Ioo l r))

end AndersonChallenge
