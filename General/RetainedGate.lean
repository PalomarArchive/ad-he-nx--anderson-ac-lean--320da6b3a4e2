module

public import General.SelectedLaw

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Disintegration on a single firing event. This uses a normalized
restriction only if that event has positive original probability. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set AndersonAC.S45
open scoped ENNReal

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem subevent {R S : Set (Experiment α ι)} (hS : MeasurableSet S)
    (hp : 0 < (W.random Q ι).real (S ∩ R)) :
    (W.conditioned Q R).restrict S =
      ENNReal.ofReal ((W.conditioned Q R).real S) • W.conditioned Q (S ∩ R) := by
  rw [conditioned,Measure.restrict_smul,Measure.restrict_restrict hS,
    measureReal_ennreal_smul_apply,measureReal_restrict_apply hS,conditioned,
    ENNReal.toReal_ofReal (by positivity),ENNReal.ofReal_mul (by positivity),smul_smul]
  rw [mul_assoc, ← ENNReal.ofReal_mul hp.le,mul_inv_cancel₀ hp.ne',ENNReal.ofReal_one,mul_one]

theorem subevent_zero {R S : Set (Experiment α ι)} (hS : MeasurableSet S)
    (hp : ¬ 0 < (W.random Q ι).real (S ∩ R)) :
    (W.conditioned Q R).restrict S = 0 := by
  have hh : W.random Q ι (S ∩ R) = 0 :=
    (measureReal_eq_zero_iff (by finiteness)).mp
      (le_antisymm (not_lt.mp hp) measureReal_nonneg)
  rw [conditioned,Measure.restrict_smul,Measure.restrict_restrict hS,
    Measure.restrict_eq_zero.mpr hh,smul_zero]

theorem subevent_integral {R S : Set (Experiment α ι)} (hS : MeasurableSet S)
    (hR : 0 < (W.random Q ι).real R) {f : Experiment α ι → ℝ} {a : ℝ}
    (hi : 0 < (W.random Q ι).real (S ∩ R) →
      (∫ ω, f ω ∂W.conditioned Q (S ∩ R)) = a) :
    (∫ ω in S, f ω ∂W.conditioned Q R) = (W.conditioned Q R).real S * a := by
  haveI := W.conditioned_prob Q hR
  by_cases hh : 0 < (W.random Q ι).real (S ∩ R)
  · rw [W.subevent Q hS hh,integral_smul_measure,hi hh,
      ENNReal.toReal_ofReal measureReal_nonneg,smul_eq_mul]
  · have hz := W.subevent_zero Q hS hh
    rw [← measureReal_restrict_apply_univ,hz,integral_zero_measure,measureReal_zero_apply,zero_mul]

theorem subevent_ae {R S : Set (Experiment α ι)} (hS : MeasurableSet S)
    {r : Experiment α ι → Prop}
    (h : 0 < (W.random Q ι).real (S ∩ R) → ∀ᵐ ω ∂W.conditioned Q (S ∩ R), r ω) :
    ∀ᵐ ω ∂W.conditioned Q R, ω ∈ S → r ω := by
  apply (ae_restrict_iff' hS).mp
  by_cases hh : 0 < (W.random Q ι).real (S ∩ R)
  · rw [W.subevent Q hS hh]
    exact Measure.ae_smul_measure (h hh) _
  · rw [W.subevent_zero Q hS hh]
    simp

end Anderson.Split
