module

public import General.ExposureBounds
public import General.MomentTransfer

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The two possible sources of a read are a physical exposure and an
auxiliary symmetric sign. The sign is used on retries and pending sites. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Seeds Sharp AndersonAC.S45 AndersonAC.Monitor Set
open scoped ENNReal

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

inductive Response (g : ℝ) (m : ℕ) (A : Set (Experiment α ι)) (ξ : Experiment α ι → ℝ)
    (j : ℕ) (v : ℝ) : Prop where
  | physical (h : W.Exposure g m A ξ j v) : Response g m A ξ j v
  | sign (he : v = level g j m) (f : Experiment α ι → ℝ)
      (hp : MeasurePreserving f (W.conditioned Q A) (twoPoint v))
      (hs : EqOn ξ f A) : Response g m A ξ j v

variable {W Q}

theorem sign_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {v L : ℝ} {f : Ω → ℝ} (hv : 0 ≤ v) (hL : 1 ≤ L)
    (hp : MeasurePreserving f μ (twoPoint v)) : MomentLaw μ v L f := by
  have hh := momentLaw_twoPoint hv hL
  refine ⟨hp.measurable,?_,?_,hp.quasiMeasurePreserving.ae hh.bounded⟩
  · have hs := hh.mean
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable measurable_id.aestronglyMeasurable] at hs
    exact hs
  · have hs := hh.variance
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable] at hs
    exact hs

theorem Response.moment {A : Set (Experiment α ι)} {ξ : Experiment α ι → ℝ}
    {g v : ℝ} {j m : ℕ} (h : W.Response Q g m A ξ j v)
    (hg : 0 < g) (hs : g ≤ 1/2) (hj : startDepth g ≤ j) (hm : j ≤ m)
    (ht : level g j m ≤ 1) (hA : MeasurableSet A) (hp : 0 < (W.random Q ι).real A)
    (hξ : Measurable ξ) :
    MomentLaw (W.conditioned Q A) v (W.inputConstant * logFactor (level g j m)^2) ξ := by
  cases h with
  | physical h => exact h.moment Q hg hs hj hm ht hA hp hξ
  | sign hv f hpres he =>
    subst v
    have hh := level_pos hg j m
    have hl := (LogLoss.at_small hh ht).1
    exact W.change_on_event Q hA hξ he (sign_moment hh.le
      (one_le_mul_of_one_le_of_one_le W.inputConstant_ge (one_le_pow₀ hl)) hpres)

end Anderson.Split
