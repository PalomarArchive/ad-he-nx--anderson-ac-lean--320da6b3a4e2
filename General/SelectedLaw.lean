module

public import General.Slots
public import General.Probes

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Restrict to a positive-probability retained event. The observation
still has the moments required by the one-port estimates. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds Filter AndersonAC.S45
open scoped ENNReal

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

def conditioned (A : Set (Experiment α ι)) : Measure (Experiment α ι) :=
  ENNReal.ofReal ((W.random Q ι).real A)⁻¹ • (W.random Q ι).restrict A

theorem conditioned_prob {A : Set (Experiment α ι)} (hA : 0 < (W.random Q ι).real A) :
    IsProbabilityMeasure (W.conditioned Q A) := by
  rw [isProbabilityMeasure_iff_real,conditioned,measureReal_ennreal_smul_apply,
    measureReal_restrict_apply_univ, ENNReal.toReal_ofReal (inv_nonneg.mpr hA.le)]
  exact inv_mul_cancel₀ hA.ne'

theorem selected_expectation {i : ι} {k : ℕ} {A : Set (Experiment α ι)}
    (hA : 0 < (W.random Q ι).real A) (ha : Before i k A)
    {f : Stream → ℝ} (hf : Integrable f streamLaw) {c : ℝ}
    (hc : streamLaw[f | past k] =ᵐ[streamLaw] fun _ => c) :
    (∫ ω, f (seeds i ω) ∂W.conditioned Q A) = c := by
  rw [conditioned,integral_smul_measure,W.retained Q ha hf hc,setIntegral_const,smul_eq_mul,
    smul_eq_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hA.le),
    ← mul_assoc,inv_mul_cancel₀ hA.ne',one_mul]

theorem selected_moments {i : ι} {k : ℕ} {A : Set (Experiment α ι)}
    (hA : 0 < (W.random Q ι).real A) (ha : Before i k A)
    {f : Stream → ℝ} {t C : ℝ} (hf : CenteredAt k f t)
    (hb : ∀ u, |f u| ≤ C * Real.sqrt t) :
    MomentLaw (W.conditioned Q A) t C (fun ω => f (seeds i ω)) :=
  ⟨hf.measurable.comp (W.seeds_preserve Q i).measurable,
    W.selected_expectation Q hA ha hf.integrable hf.mean,
    W.selected_expectation Q hA ha hf.square hf.variance,
    ae_of_all _ fun ω => hb _⟩

theorem selected_ordinary {i : ι} {k : ℕ} {A : Set (Experiment α ι)}
    (hA : 0 < (W.random Q ι).real A) (ha : Before i k A)
    {g η : ℝ} (hg : 0 < g) (hs : g ≤ 1/2) (hη : 0 ≤ η) (hle : η ≤ Scales.residual g k) :
    MomentLaw (W.conditioned Q A) (Scales.residual g k + η)
      (loss W.C (Scales.residual g k + η))
      (fun ω => W.reveal.ordinary g η k (seeds i ω)) :=
  W.selected_moments Q hA ha (W.reveal.ordinary_input hg k hη hle)
    (W.ordinary_envelope hg hs k hη hle)

theorem selected_clearing {i : ι} {k : ℕ} {A : Set (Experiment α ι)}
    (hA : 0 < (W.random Q ι).real A) (ha : Before i k A) (g : ℝ) :
    (∫ ω, W.reveal.clearing g k (seeds i ω) ∂W.conditioned Q A) = 0 ∧
    (∫ ω, (W.reveal.clearing g k (seeds i ω))^2 ∂W.conditioned Q A) = Scales.residual g k := by
  have hc := W.reveal.clearing_input g k
  exact ⟨W.selected_expectation Q hA ha hc.integrable hc.mean,
    W.selected_expectation Q hA ha hc.square hc.variance⟩

end Anderson.Split
