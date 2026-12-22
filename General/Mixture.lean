module

public import General.Moments
public import General.Posterior
public import General.Pruning

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Convex combinations of actual site laws and normalized restrictions. -/
noncomputable section
namespace Anderson.Posterior
open MeasureTheory Set Pruning
open scoped ENNReal

def combine (q : ℝ) (μ ν : Measure ℝ) :=
  ENNReal.ofReal q • μ + ENNReal.ofReal (1-q) • ν

variable {q : ℝ} {μ ν : Measure ℝ}

theorem finite_scale (r : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal r • μ) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem combine_prob (hq : q ∈ Icc (0:ℝ) 1) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (combine q μ ν) := by
  refine ⟨?_⟩
  rw [combine, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2), add_sub_cancel, ENNReal.ofReal_one]

theorem combine_real (hq : q ∈ Icc (0:ℝ) 1) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set ℝ) :
    (combine q μ ν).real s = mix q (μ.real s) (ν.real s) := by
  have := finite_scale q μ
  have := finite_scale (1-q) ν
  rw [combine, measureReal_add_apply, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hq.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2)]
  rfl

theorem measure_ext_real [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s, MeasurableSet s → μ.real s = ν.real s) : μ = ν := by
  ext s hs
  have he := congrArg ENNReal.ofReal (h s hs)
  rwa [Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _),
    ENNReal.ofReal_toReal (measure_ne_top ν _)] at he

theorem combine_ae {p : ℝ → Prop} (hμ : ∀ᵐ x ∂μ, p x) (hν : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ x ∂combine q μ ν, p x := by
  apply ae_add_measure_iff.mpr
  exact ⟨hμ.filter_mono ((Measure.absolutelyContinuous_refl _).smul_left _).ae_le,
    hν.filter_mono ((Measure.absolutelyContinuous_refl _).smul_left _).ae_le⟩

theorem combine_le (hq : q ∈ Icc (0:ℝ) 1) {ζ : Measure ℝ} (hμ : μ ≤ ζ) (hν : ν ≤ ζ) :
    combine q μ ν ≤ ζ := by
  intro s
  rw [combine, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul]
  refine (add_le_add (mul_le_mul_right (hμ s) _) (mul_le_mul_right (hν s) _)).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2),
    add_sub_cancel, ENNReal.ofReal_one, one_mul]

theorem dom_mono {r s : ℝ} (hrs : r ≤ s)
    (hμ : μ ≤ ENNReal.ofReal r • (volume : Measure ℝ)) :
    μ ≤ ENNReal.ofReal s • (volume : Measure ℝ) := by
  intro S
  refine (hμ S).trans ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hrs) _

def mixture (X Y : Law) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : Law where
  μ := combine q X.μ Y.μ
  prob := combine_prob hq _ _
  R := max X.R Y.R
  Rpos := X.Rpos.trans_le (le_max_left _ _)
  support := combine_ae (X.support.mono fun _ hx => hx.trans (le_max_left _ _))
    (Y.support.mono fun _ hx => hx.trans (le_max_right _ _))
  B := max X.B Y.B
  Bpos := X.Bpos.trans_le (le_max_left _ _)
  density := combine_le hq (dom_mono (le_max_left _ _) X.density)
    (dom_mono (le_max_right _ _) Y.density)

theorem combine_integral (hq : q ∈ Icc (0:ℝ) 1) (X Y : Law) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂combine q X.μ Y.μ) = mix q (∫ x, f x ∂X.μ) (∫ x, f x ∂Y.μ) := by
  rw [combine, integral_add_measure
    ((X.continuous_int hf).smul_measure ENNReal.ofReal_ne_top)
    ((Y.continuous_int hf).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hq.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2)]
  rfl

theorem mean_of_combine (hq : q ∈ Icc (0:ℝ) 1) {P X Y : Law}
    (h : P.μ = combine q X.μ Y.μ) : P.mean = mix q X.mean Y.mean := by
  unfold Law.mean
  rw [h]
  exact combine_integral hq X Y (f := fun x => x) continuous_id

theorem variance_of_combine (hq : q ∈ Icc (0:ℝ) 1) {P X Y : Law}
    (h : P.μ = combine q X.μ Y.μ) :
    P.variance = mixtureVariance X.mean Y.mean X.variance Y.variance q := by
  have he := combine_integral hq X Y (f := fun x => x^2) (continuous_id.pow 2)
  rw [← h, P.raw_second, X.raw_second, Y.raw_second, mean_of_combine hq h] at he
  exact eq_sub_of_add_eq he

theorem mixture_zero (X Y : Law) (hz : (0:ℝ) ∈ Icc (0:ℝ) 1) :
    (mixture X Y 0 hz).μ = Y.μ := by simp [mixture, combine]

theorem mixture_one (X Y : Law) (ho : (1:ℝ) ∈ Icc (0:ℝ) 1) :
    (mixture X Y 1 ho).μ = X.μ := by simp [mixture, combine]

theorem mixture_barycenter (X Y : Law) {l r p q : ℝ}
    (hl : l ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1)
    (he : ∀ x y, mix p (mix l x y) (mix r x y) = mix q x y) :
    combine p (mixture X Y l hl).μ (mixture X Y r hr).μ = combine q X.μ Y.μ := by
  have := combine_prob hp (mixture X Y l hl).μ (mixture X Y r hr).μ
  have := combine_prob hq X.μ Y.μ
  apply measure_ext_real
  intro S _
  rw [combine_real hp, combine_real hq]
  change mix p ((combine l X.μ Y.μ).real S) ((combine r X.μ Y.μ).real S) = _
  rw [combine_real hl, combine_real hr, he]

end Anderson.Posterior
