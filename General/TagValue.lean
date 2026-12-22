module

public import General.SelectedLaw

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Inspecting the tag of a site need not inspect the value to be installed
if it is deleted. This conditional calculation allows all the seeds,
the outcomes at the other sites and the scheduler. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds
open scoped ENNReal

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

def mark (i : ι) (ω : Experiment α ι) := (ω.2 i).2.1

theorem mark_preserves (i : ι) :
    MeasurePreserving (mark i) (W.random Q ι) W.τ.μ := by
  have he : MeasurePreserving (fun z : ι → Input => z i) (W.ensemble ι) W.site :=
    ⟨measurable_pi_apply i,W.coordinate ι i⟩
  have h : MeasurePreserving (fun z : Input => z.2.1) W.site W.τ.μ :=
    measurePreserving_fst.comp measurePreserving_snd
  exact h.comp (he.comp measurePreserving_snd)

def Hidden (i : ι) (A : Set (Experiment α ι)) : Prop :=
  MeasurableSet A ∧ ∀ (z : Experiment α ι × ℝ) (u : Stream) (x : ℝ),
    insertStream i ((z,x),u) ∈ A ↔ insertStream i ((z,0),u) ∈ A

theorem mark_retained {i : ι} {A : Set (Experiment α ι)} (hA : Hidden i A)
    {f : ℝ → ℝ} (hf : Integrable f W.τ.μ) :
    (∫ ω in A, f (mark i ω) ∂W.random Q ι) =
      ∫ _ in A, (∫ x, f x ∂W.τ.μ) ∂W.random Q ι := by
  let c := ∫ x, f x ∂W.τ.μ
  let ν := (W.random Q ι).prod unitSeed
  let M := (ν.prod W.τ.μ).prod streamLaw
  let R := insertStream (α := α) i
  have hp : MeasurePreserving R M (W.random Q ι) := W.insert_preserves Q i
  let X := A.indicator (fun ω => f (mark i ω))
  let Y := A.indicator (fun _ => c)
  have hi : Integrable X (W.random Q ι) :=
    ((W.mark_preserves Q i).integrable_comp_of_integrable hf).indicator hA.1
  have hj : Integrable Y (W.random Q ι) := (integrable_const c).indicator hA.1
  have hi' := hp.integrable_comp_of_integrable hi
  have hj' := hp.integrable_comp_of_integrable hj
  rw [← integral_indicator hA.1, ← integral_indicator hA.1]
  change (∫ ω, X ω ∂W.random Q ι) = ∫ ω, Y ω ∂W.random Q ι
  have hx := hi.aestronglyMeasurable
  have hy := hj.aestronglyMeasurable
  rw [← hp.map_eq] at hx hy ⊢
  rw [integral_map hp.measurable.aemeasurable hx, integral_map hp.measurable.aemeasurable hy]
  change (∫ x, (X ∘ R) x ∂(ν.prod W.τ.μ).prod streamLaw) = ∫ x, (Y ∘ R) x ∂(ν.prod W.τ.μ).prod streamLaw
  rw [integral_prod_symm _ hi',integral_prod_symm _ hj']
  apply integral_congr_ae
  filter_upwards [hi'.prod_left_ae, hj'.prod_left_ae] with u hu hv
  rw [integral_prod _ hu,integral_prod _ hv]
  apply integral_congr_ae
  filter_upwards with z
  have he (x : ℝ) : mark i (R ((z,x),u)) = x := by simp [mark,R,insertStream,replace]
  have hm (x : ℝ) : R ((z,x),u) ∈ A ↔ R ((z,0),u) ∈ A := hA.2 z u x
  by_cases h : R ((z,0),u) ∈ A
  · have h' (x : ℝ) := (hm x).mpr h
    simp [X,Y,Function.comp_def,h',he,c]
  · have h' (x : ℝ) := mt (hm x).mp h
    simp [X,Y,Function.comp_def,h']

theorem mark_expected {i : ι} {A : Set (Experiment α ι)} (hA : Hidden i A)
    (hp : 0 < (W.random Q ι).real A)
    {f : ℝ → ℝ} (hf : Integrable f W.τ.μ) :
    (∫ ω, f (mark i ω) ∂W.conditioned Q A) = ∫ x, f x ∂W.τ.μ := by
  rw [conditioned,integral_smul_measure,W.mark_retained Q hA hf,setIntegral_const,smul_eq_mul,
    smul_eq_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),
    ← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

end Anderson.Split
