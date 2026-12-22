module

public import General.UniformRestore
public import General.WeakDisorder

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Corollary 6 stated directly for an arbitrary realization of independent
site variables. The disorder threshold precedes both the site measure and
the probability space. -/
noncomputable section
namespace AndersonChallenge
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The two bounds on the law suffice to select the threshold. Neither a
density representative nor a support radius is used to define the operator.
The endpoints include the energy shift from the mean. -/
def UniformWeakDisorder (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ R B : ℝ, 0 < R → 0 < B →
    ∃ c : ℝ, 0 < c ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        (∀ᵐ x ∂μ, x ∈ Icc (-R) R) →
        (∃ f : ℝ → ℝ≥0∞, μ = volume.withDensity f ∧
          ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal B) →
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
                    ∀ l r : ℝ, l < r → Ioo l r ⊆ Ioo a b → 0 < ν (Ioo l r))

end AndersonChallenge

namespace Anderson
open MeasureTheory ProbabilityTheory Set AndersonChallenge
open scoped ENNReal

set_option maxHeartbeats 1800000 in
theorem CorollarySix.independent {e₂ : ℝ} (h : CorollarySix e₂) (he : 0 < e₂) :
    UniformWeakDisorder e₂ := by
  intro d hd R B hR hB
  obtain ⟨c,hc,hband⟩ := h d hd R B hR hB
  refine ⟨c,hc,?_⟩
  intro μ hμ hs hρ g hg hgc
  obtain ⟨f,hm,hf⟩ := hρ
  have hdom : μ ≤ ENNReal.ofReal B • (volume : Measure ℝ) := by
    rw [hm,← withDensity_const]
    apply withDensity_mono
    exact hf
  let P : Law := ⟨μ,hμ,R,hR,hs.mono fun _ hx => abs_le.mpr hx,B,hB,hdom⟩
  refine ⟨edges_ordered d he (g * P.mean),?_⟩
  intro Ω mΩ ρ hprob V hV hi hl
  have hp := iid_preserving P ρ V hV hi hl
  have hb := hp.quasiMeasurePreserving.ae (hband P le_rfl le_rfl g hg hgc)
  have heq := hp.quasiMeasurePreserving.ae (H_ae_formula P g d)
  filter_upwards [hb,heq] with ω hw hformula
  let T := H P g (fun i => V i ω)
  refine ⟨⟨T,hformula⟩,?_⟩
  intro A hA
  have hAT : A = T := by
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext x
    exact (hA u x).trans (hformula u x).symm
  subst A
  exact ⟨H_selfAdjoint P g _,hw.spectrum_mem,hw.moment_conclusions (H_selfAdjoint P g _)⟩

end Anderson
