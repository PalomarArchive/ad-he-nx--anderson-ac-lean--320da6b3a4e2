module

public import General.RankSource
public import General.Response

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A retry or a pending port can receive a new symmetric sign. The
event determining whether the port is used has to be invariant under
the transposition of the two values in its reserved tape cell. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set AndersonAC.Monitor
open scoped ENNReal

theorem two_point_of_swap {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (he : T ⁻¹' A = Aᶜ) (v : ℝ) :
    MeasurePreserving (fun ω => if ω ∈ A then Real.sqrt v else -Real.sqrt v)
      μ (twoPoint v) := by
  classical
  have hh : μ Aᶜ = μ A := by rw [← he,hT.measure_preimage hA.nullMeasurableSet]
  have hhalf : μ A = 2⁻¹ := by
    have hs := measure_add_measure_compl (μ := μ) hA
    rw [hh,← two_mul,measure_univ] at hs
    calc μ A = 2⁻¹ * (2 * μ A) := by
            rw [← mul_assoc,ENNReal.inv_mul_cancel two_ne_zero (by norm_num),one_mul]
         _ = _ := by rw [hs,mul_one]
  let f : Ω → ℝ := fun ω => if ω ∈ A then Real.sqrt v else -Real.sqrt v
  have hf : Measurable f := Measurable.ite hA measurable_const measurable_const
  refine ⟨hf,?_⟩
  ext B hB
  change Measure.map f μ B = _
  rw [Measure.map_apply hf hB,twoPoint,Measure.smul_apply,Measure.add_apply,
     Measure.dirac_apply' _ hB,Measure.dirac_apply' _ hB,smul_eq_mul]
  by_cases hp : Real.sqrt v ∈ B <;> by_cases hn : -Real.sqrt v ∈ B
  · have hb : f ⁻¹' B = univ := by ext ω; by_cases h : ω ∈ A <;> simp [f,h,hp,hn]
    rw [hb,measure_univ,indicator_of_mem hp,indicator_of_mem hn]
    simp only [Pi.one_apply,one_add_one_eq_two]
    exact (ENNReal.inv_mul_cancel two_ne_zero (by norm_num)).symm
  · have hb : f ⁻¹' B = A := by ext ω; by_cases h : ω ∈ A <;> simp [f,h,hp,hn]
    rw [hb,hhalf,indicator_of_mem hp,indicator_of_notMem hn]
    simp
  · have hb : f ⁻¹' B = Aᶜ := by ext ω; by_cases h : ω ∈ A <;> simp [f,h,hp,hn]
    rw [hb,hh,hhalf,indicator_of_notMem hp,indicator_of_mem hn]
    simp
  · have hb : f ⁻¹' B = ∅ := by ext ω; by_cases h : ω ∈ A <;> simp [f,h,hp,hn]
    rw [hb,measure_empty,indicator_of_notMem hp,indicator_of_notMem hn]
    simp

end Anderson.Scheduling
