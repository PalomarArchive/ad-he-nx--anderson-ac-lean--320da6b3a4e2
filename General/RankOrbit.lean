module

public import General.UniformChoice
public import General.SelectedLaw

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A rank is uniform given a history if pairs of its values can be
exchanged while preserving both the history and the retained event. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Set

variable {Ω U : Type} [mΩ : MeasurableSpace Ω] [DecidableEq U] [Fintype U]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}

theorem fresh_of_equal (d : Ω → U) (hm : m ≤ mΩ)
    (hd : ∀ u, MeasurableSet[mΩ] {ω | d ω = u})
    (hs : ∀ A, MeasurableSet[m] A → ∀ u v,
      μ.real (A ∩ {ω | d ω = u}) = μ.real (A ∩ {ω | d ω = v})) :
    Fresh (mΩ := mΩ) μ m d := by
  letI : MeasurableSpace Ω := mΩ
  refine ⟨hd,fun u => ?_⟩
  letI : Nonempty U := ⟨u⟩
  have hc : (Fintype.card U : ℝ) ≠ 0 := by positivity
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (flag_int (mΩ := mΩ) (μ := μ) hd u)
    (fun _ _ _ => (integrable_const _).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  intro A hA _
  have he (v : U) : (∫ ω in A, flag d v ω ∂μ) = μ.real (A ∩ {ω | d ω = v}) := by
    have hh : flag d v = {ω | d ω = v}.indicator (fun _ => (1:ℝ)) := by
      funext ω
      simp [flag,indicator]
    rw [hh,setIntegral_indicator (hd v),setIntegral_const,smul_eq_mul,mul_one]
  have hb (v : U) : (∫ ω in A, flag d v ω ∂μ) = ∫ ω in A, flag d u ω ∂μ := by
    rw [he,he,hs A hA v u]
  have hsum : (∑ _ : U, ∫ ω in A, flag d u ω ∂μ) = μ.real A := by
    calc
      _ = ∑ v : U, ∫ ω in A, flag d v ω ∂μ := Finset.sum_congr rfl fun v _ => (hb v).symm
      _ = ∫ _ in A, (1:ℝ) ∂μ := by
        rw [← integral_finsetSum _ (fun v _ => (flag_int (mΩ := mΩ) (μ := μ) hd v).integrableOn)]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by simp [flag]
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  rw [setIntegral_const,smul_eq_mul,← hsum]
  field_simp

end Anderson.Scheduling

namespace Anderson.Split
open MeasureTheory Set Scheduling
open scoped ENNReal

variable {α ι U : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable [Fintype U] [DecidableEq U]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem fresh_rank {R : Set (Experiment α ι)} (hR : MeasurableSet R)
    (hp : 0 < (W.random Q ι).real R) {m : MeasurableSpace (Experiment α ι)}
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Experiment α ι)))
    (d : Experiment α ι → U) (hd : ∀ u, MeasurableSet[Prod.instMeasurableSpace] {ω | d ω = u})
    (hs : ∀ A, MeasurableSet[m] A → ∀ u v, ∃ f : Experiment α ι → Experiment α ι,
      @MeasurePreserving _ _ Prod.instMeasurableSpace Prod.instMeasurableSpace f (W.random Q ι) (W.random Q ι) ∧
      f ⁻¹' ((A ∩ {ω | d ω = v}) ∩ R) = (A ∩ {ω | d ω = u}) ∩ R) :
    Fresh (mΩ := Prod.instMeasurableSpace) (W.conditioned Q R) m d := by
  letI : MeasurableSpace (Experiment α ι) := Prod.instMeasurableSpace
  haveI := W.conditioned_prob Q hp
  refine fresh_of_equal (mΩ := Prod.instMeasurableSpace) (μ := W.conditioned Q R) d hm hd ?_
  intro A hA u v
  obtain ⟨f,hf,he⟩ := hs A hA u v
  have hh := hf.measureReal_preimage (((hm _ hA).inter (hd v)).inter hR).nullMeasurableSet
  rw [he] at hh
  rw [conditioned,measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
    measureReal_restrict_apply ((hm _ hA).inter (hd u)),
    measureReal_restrict_apply ((hm _ hA).inter (hd v)),hh]

end Anderson.Split
