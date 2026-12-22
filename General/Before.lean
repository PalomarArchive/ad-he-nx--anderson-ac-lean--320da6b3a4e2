module

public import General.Resample

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Revealed events at a selected site. The history may use arbitrary
information about the other sites and about the scheduling variables.
Its sections in the selected stream can only use the first k draws. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds Filter
open scoped ENNReal

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι]

def Before (i : ι) (k : ℕ) (A : Set (Experiment α ι)) : Prop :=
  MeasurableSet A ∧ ∀ z : Exterior α ι,
    MeasurableSet[past k] {u | insertStream i (z,u) ∈ A}

theorem Before.inter {i : ι} {k : ℕ} {A B : Set (Experiment α ι)}
    (ha : Before i k A) (hb : Before i k B) : Before i k (A ∩ B) :=
  ⟨ha.1.inter hb.1,fun z => (ha.2 z).inter (hb.2 z)⟩

theorem Before.mono {i : ι} {k l : ℕ} {A : Set (Experiment α ι)}
    (ha : Before i k A) (hkl : k ≤ l) : Before i l A :=
  ⟨ha.1,fun z => past_mono hkl _ (ha.2 z)⟩

theorem before_seed (i : ι) {k : ℕ} {B : Set Stream} (hB : MeasurableSet[past k] B) :
    Before i k ((seeds (α := α) i) ⁻¹' B) := by
  have hm : Measurable (seeds (α := α) i) :=
    measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨(past_le k _ hB).preimage hm,fun z => ?_⟩
  simpa only [mem_preimage,seeds,insertStream,replace,ite_true,ofPred_mem_eq] using hB

theorem before_other (i j : ι) (hij : j ≠ i) (k : ℕ) {B : Set Input} (hB : MeasurableSet B) :
    Before i k {ω : Experiment α ι | ω.2 j ∈ B} := by
  refine ⟨hB.preimage ((measurable_pi_apply j).comp measurable_snd),fun z => ?_⟩
  have h : Measurable[past k] (fun _ : Stream => z.1.1.2 j) := measurable_const
  simpa only [mem_setOf_eq,insertStream,replace,if_neg hij,preimage] using hB.preimage h

theorem retained_product {β : Type} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    {k : ℕ} {f : Stream → ℝ} (hf : Integrable f streamLaw) {c : ℝ}
    (hc : streamLaw[f | past k] =ᵐ[streamLaw] fun _ => c)
    {A : Set (β × Stream)} (ha : MeasurableSet A)
    (hsec : ∀ z, MeasurableSet[past k] {u | (z,u) ∈ A}) :
    (∫ x in A, f x.2 ∂ν.prod streamLaw) = ∫ _ in A, c ∂ν.prod streamLaw := by
  have hi : Integrable (fun x : β × Stream => f x.2) (ν.prod streamLaw) :=
    measurePreserving_snd.integrable_comp_of_integrable hf
  rw [← integral_indicator ha, ← integral_indicator ha,
    integral_prod _ (hi.indicator ha),integral_prod _ ((integrable_const c).indicator ha)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  let E := {u | (z,u) ∈ A}
  have hm : MeasurableSet E := past_le k _ (hsec z)
  have he (g : Stream → ℝ) :
      (fun u => A.indicator (fun x => g x.2) (z,u)) = E.indicator g := by
    funext u
    by_cases h : (z,u) ∈ A <;> simp [E,h]
  dsimp only
  rw [he f, he (fun _ => c), integral_indicator hm, integral_indicator hm,
    ← setIntegral_condExp (past_le k) hf (hsec z)]
  exact integral_congr_ae (ae_restrict_of_ae hc)

variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]
variable [Fintype ι]

theorem retained {i : ι} {k : ℕ} {A : Set (Experiment α ι)}
    (ha : Before i k A) {f : Stream → ℝ} (hf : Integrable f streamLaw) {c : ℝ}
    (hc : streamLaw[f | past k] =ᵐ[streamLaw] fun _ => c) :
    (∫ ω in A, f (seeds i ω) ∂W.random Q ι) = ∫ _ in A, c ∂W.random Q ι := by
  have hp := W.insert_preserves Q i
  have hfi : Integrable (fun ω : Experiment α ι => f (seeds i ω)) (W.random Q ι) :=
    (W.seeds_preserve Q i).integrable_comp_of_integrable hf
  have changeVars (g : Experiment α ι → ℝ) (hg : Integrable g (W.random Q ι)) :
      (∫ ω in A, g ω ∂W.random Q ι) =
      ∫ z in insertStream i ⁻¹' A, g (insertStream i z) ∂(W.exterior Q ι).prod streamLaw := by
    have hu := (hg.indicator ha.1).aestronglyMeasurable
    rw [← hp.map_eq] at hu
    rw [← integral_indicator ha.1, ← hp.map_eq, integral_map hp.measurable.aemeasurable hu,
      ← integral_indicator (ha.1.preimage hp.measurable)]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    by_cases h : insertStream i z ∈ A <;> simp [h]
  rw [changeVars _ hfi, changeVars _ (integrable_const _)]
  simp_rw [seeds_insert]
  exact retained_product (W.exterior Q ι) hf hc (ha.1.preimage hp.measurable) ha.2

end Anderson.Split
