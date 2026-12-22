module

public import General.ConcreteProgramPivot
public import General.Deficit

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! On a running branch the conditional kernel of a predictable clearing
pivot satisfies the scalar law including its finite-volume variance
deficit. The one-variable gamma theorem is then valid simultaneously
for every admissible prestate at that pivot. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Set ProbabilityTheory Sharp AndersonAC.S45
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

section Kernel
variable {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (M : MeasurableSpace Ω) (ξ : Ω → ℝ)

abbrev pivotKernel (ω : Ω) : Measure ℝ :=
  (@condDistrib Ω Ω ℝ _ _ _ mΩ M ξ id μ _) ω

theorem pivot_formula (hm : M ≤ mΩ) (hf : Measurable[mΩ] ξ)
    {f : ℝ → ℝ} (h : StronglyMeasurable f) (hi : Integrable (fun ω => f (ξ ω)) μ) :
    μ[fun ω => f (ξ ω) | M] =ᵐ[μ] fun ω => ∫ y, f y ∂pivotKernel (mΩ := mΩ) μ M ξ ω := by
  have hid : @Measurable Ω Ω mΩ M id := fun _ h => hm _ h
  simpa only [MeasurableSpace.comap_id, id_eq] using
    (condExp_ae_eq_integral_condDistrib hid hf.aemeasurable h hi)

theorem pivot_support (hm : M ≤ mΩ) (hf : Measurable[mΩ] ξ)
    {E : Set Ω} (he : MeasurableSet[M] E) {B : ℝ}
    (hb : ∀ ω ∈ E, |ξ ω| ≤ B) :
    ∀ᵐ ω ∂μ, ω ∈ E → ∀ᵐ y ∂pivotKernel (mΩ := mΩ) μ M ξ ω, |y| ≤ B := by
  let D := {y : ℝ | B < |y|}
  let f := D.indicator (fun _ => (1:ℝ))
  have hd : MeasurableSet D := measurableSet_lt measurable_const continuous_abs.measurable
  have h : StronglyMeasurable f := stronglyMeasurable_const.indicator hd
  have hi : Integrable (fun ω => f (ξ ω)) μ := by
    refine Integrable.of_bound (h.comp_measurable hf).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun ω => by simp [f, indicator]; split <;> simp
  have hz : E.indicator (fun ω => f (ξ ω)) = 0 := by
    funext ω
    by_cases hw : ω ∈ E
    · have hnot : ξ ω ∉ D := not_lt.mpr (hb _ hw)
      rw [indicator_of_mem hw, show f (ξ ω) = 0 from indicator_of_notMem hnot _]
      rfl
    · exact indicator_of_notMem hw _
  have hind := condExp_indicator hi he
  rw [hz,condExp_zero] at hind
  filter_upwards [hind,pivot_formula (mΩ := mΩ) μ M ξ hm hf h hi] with ω hi' hform hw
  rw [indicator_of_mem hw, hform] at hi'
  have hz' : (pivotKernel (mΩ := mΩ) μ M ξ ω).real D = 0 := by
    simpa [f,integral_indicator_const _ hd] using hi'.symm
  have hD : pivotKernel (mΩ := mΩ) μ M ξ ω D = 0 := (measureReal_eq_zero_iff (μ := pivotKernel (mΩ := mΩ) μ M ξ ω) (s := D)).mp hz'
  rw [ae_iff]
  simpa [D] using hD

theorem pivot_scalar (hm : M ≤ mΩ) (hf : Measurable[mΩ] ξ)
    (hi : Integrable ξ μ) (hi' : Integrable (fun ω => ξ ω ^ 2) μ)
    {E : Set Ω} (he : MeasurableSet[M] E) {L t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η)
    (hb : ∀ ω ∈ E, |ξ ω| ≤ L * Real.sqrt t)
    (ha : ∀ᵐ ω ∂μ, ω ∈ E → μ[ξ | M] ω = 0 ∧ μ[fun z => ξ z ^ 2 | M] ω = t-η) :
    ∀ᵐ ω ∂μ, ω ∈ E → ScalarLaw (pivotKernel (mΩ := mΩ) μ M ξ ω) t (1-η/t) L id := by
  have h₁ := pivot_formula (mΩ := mΩ) μ M ξ hm hf (f := id) stronglyMeasurable_id hi
  have h₂ := pivot_formula (mΩ := mΩ) μ M ξ hm hf (f := fun z => z ^ 2)
    (measurable_id.pow_const 2).stronglyMeasurable hi'
  filter_upwards [h₁,h₂,pivot_support (mΩ := mΩ) μ M ξ hm hf he hb,ha] with ω h1 h2 h3 h4 hw
  refine ⟨measurable_id,h1.symm.trans (h4 hw).1,?_,h3 hw,
    sub_le_self _ (div_nonneg hη ht.le)⟩
  rw [sub_mul,one_mul,div_mul_cancel₀ _ ht.ne']
  exact h2.symm.trans (h4 hw).2

end Kernel

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem pivot_gamma {R E : Set (Experiment α ι)} (hR : 0 < (W.random Q ι).real R)
    {M : MeasurableSpace (Experiment α ι)}
    (hm : M ≤ (Prod.instMeasurableSpace : MeasurableSpace (Experiment α ι)))
    {g : ℝ} {j m : ℕ} (hg : 0 < g) (hs : g ≤ 1/2)
    (hj : startDepth g ≤ j) (hj' : 2*j ≤ m)
    (pivot : Experiment α ι → ι) (ξ : Experiment α ι → ℝ)
    (he : ∀ i, MeasurableSet[M] {ω | ω ∈ E ∧ pivot ω = i})
    (hf : Measurable[Prod.instMeasurableSpace] ξ)
    (hi : Integrable ξ (W.conditioned Q R))
    (hi' : Integrable (fun ω => ξ ω ^ 2) (W.conditioned Q R))
    (hx : ∀ ω ∈ E, ξ ω = W.reveal.clearing g (j-startDepth g) (seeds (pivot ω) ω))
    (hbefore : ∀ i A, MeasurableSet[M] A →
      Before i (j-startDepth g) ((A ∩ {ω | ω ∈ E ∧ pivot ω = i}) ∩ R))
    {C L : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L) (hloss : loss W.C (level g j m) ≤ L)
    (ht' : level g j m ≤ 1) (hsmall : Real.sqrt (level g j m)*L < (4*C^2)⁻¹) :
    letI := W.conditioned_prob Q hR
    ∀ᵐ ω ∂W.conditioned Q R, ω ∈ E →
      ∀ (I : Type) [Fintype I] [DecidableEq I] (s : AndersonAC.S45.State I) (x : I),
      ‖s.g x x‖ + ‖s.r x‖ ≤ C →
      LogLoss.GammaEstimate
        (pivotKernel (mΩ := Prod.instMeasurableSpace) (W.conditioned Q R) M ξ ω)
        (level g j m) (60*C^5*L + 4*C) s x id := by
  let : MeasurableSpace (Experiment α ι) := Prod.instMeasurableSpace
  have := W.conditioned_prob Q hR
  obtain ⟨hb,_,hr,ha⟩ :=
    W.pivot_moments Q hR hm hg hs hj hj' pivot ξ he hf hi hi' hx hbefore
  have hrunning : MeasurableSet[M] E := by
    have hu : E = ⋃ i, {ω | ω ∈ E ∧ pivot ω = i} := by ext; simp
    rw [hu]
    exact MeasurableSet.iUnion he
  have ht := level_pos hg j m
  have hη : 0 ≤ height g m := by unfold height; positivity
  have hbound (ω) (hw : ω ∈ E) : |ξ ω| ≤ L * Real.sqrt (level g j m) := by
    refine (hb ω hw).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right hloss (Real.sqrt_nonneg _)))
    unfold loss Realization.allowance
    have hc := W.pos
    nlinarith [show 0 ≤ W.C * Real.sqrt (level g j m) *
      (1 + Real.log (level g j m)⁻¹)^2 by positivity]
  filter_upwards [pivot_scalar (W.conditioned Q R) M ξ hm hf hi hi' hrunning ht hη hbound ha]
    with ω hl hw
  intro I _ _ s x hx
  exact with_deficit hC hL ht ht' hη hr hsmall _ s x id hx (hl hw)

end Anderson.Split
