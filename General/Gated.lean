module

public import General.Before

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A slot can be unoccupied or have an index selected by newly exposed
permutation information. The slot event need not be past measurable. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds Filter
open scoped ENNReal Classical

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem conditional_mask {i : ι} {k : ℕ} {m : MeasurableSpace (Experiment α ι)}
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Experiment α ι))) {E : Set (Experiment α ι)}
    (h : ∀ A, MeasurableSet[m] A → Before i k (A ∩ E))
    {f : Stream → ℝ} (hf : Integrable f streamLaw) {c : ℝ}
    (hc : streamLaw[f | past k] =ᵐ[streamLaw] fun _ => c) :
    (W.random Q ι)[E.indicator (fun ω => f (seeds i ω)) | m] =ᵐ[W.random Q ι]
      fun ω => c * (W.random Q ι)[E.indicator (fun _ => (1:ℝ)) | m] ω := by
  let μ := W.random Q ι
  have he : MeasurableSet[Prod.instMeasurableSpace] E := by simpa only [univ_inter] using (h _ MeasurableSet.univ).1
  let g := E.indicator (fun _ => (1:ℝ))
  have hg : Integrable g μ := (integrable_const _).indicator he
  have hci : Integrable (μ[g | m]) μ := integrable_condExp
  have hcm : StronglyMeasurable[m] (μ[g | m]) := stronglyMeasurable_condExp
  have hfi : Integrable (E.indicator (fun ω => f (seeds i ω))) μ :=
    ((W.seeds_preserve Q i).integrable_comp_of_integrable hf).indicator he
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfi
    (fun _ _ _ => (hci.const_mul c).integrableOn) ?_
    (stronglyMeasurable_const.mul hcm).aestronglyMeasurable).symm
  intro A hA _
  rw [integral_const_mul, setIntegral_condExp hm hg hA]
  unfold g
  rw [setIntegral_indicator he, setIntegral_indicator he, W.retained Q (h A hA) hf hc,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

/-- At a slot occupied by i, recording the value from the selected site
and recording it from i are identical after multiplication by the flag. -/
theorem conditional_slot {m : MeasurableSpace (Experiment α ι)}
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Experiment α ι))) (run : Experiment α ι → Bool) (slot : Experiment α ι → ι)
    (i : ι) (k : ℕ)
    (h : ∀ A, MeasurableSet[m] A → Before i k (A ∩ {ω | run ω = true ∧ slot ω = i}))
    {f : Stream → ℝ} (hf : Integrable f streamLaw) {c : ℝ}
    (hc : streamLaw[f | past k] =ᵐ[streamLaw] fun _ => c) :
    (W.random Q ι)[fun ω => if run ω = true ∧ slot ω = i then f (seeds (slot ω) ω) else 0 | m]
      =ᵐ[W.random Q ι] fun ω =>
      c * (W.random Q ι)[fun z => if run z = true ∧ slot z = i then (1:ℝ) else 0 | m] ω := by
  let E := {ω | run ω = true ∧ slot ω = i}
  have he : (fun ω => if run ω = true ∧ slot ω = i then f (seeds (slot ω) ω) else 0) =
      E.indicator (fun ω => f (seeds i ω)) := by
    funext ω
    by_cases hω : run ω = true ∧ slot ω = i
    · rw [if_pos hω,indicator_of_mem (show ω ∈ E from hω),hω.2]
    · rw [if_neg hω,indicator_of_notMem (show ω ∉ E from hω)]
  have he' : (fun z => if run z = true ∧ slot z = i then (1:ℝ) else 0) =
      E.indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases hz : run z = true ∧ slot z = i
    · rw [if_pos hz,indicator_of_mem (show z ∈ E from hz)]
    · rw [if_neg hz,indicator_of_notMem (show z ∉ E from hz)]
  rw [he,he']
  exact W.conditional_mask Q hm h hf hc

end Anderson.Split
