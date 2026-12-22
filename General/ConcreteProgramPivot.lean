module

public import General.PhysicalInputs
public import General.GateExpectation

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional input at a predictable clearing pivot. The running event
can include all guards of the heat trial. No randomization of the pivot
or restriction on the rule choosing the maximum is necessary. The
suffix must be unread on the branch that requests it. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Set
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem selected_at_gate {R E : Set (Experiment α ι)} (hR : 0 < (W.random Q ι).real R)
    {M : MeasurableSpace (Experiment α ι)}
    (hm : M ≤ (Prod.instMeasurableSpace : MeasurableSpace (Experiment α ι)))
    (he : MeasurableSet[M] E) {f : Experiment α ι → ℝ}
    (hf : Measurable[Prod.instMeasurableSpace] f)
    (hi : Integrable f (W.conditioned Q R)) {B a : ℝ} (hb : 0 ≤ B)
    (hbf : ∀ ω ∈ E, |f ω| ≤ B)
    (h : ∀ A, MeasurableSet[M] A → 0 < (W.random Q ι).real ((A ∩ E) ∩ R) →
      (∫ ω, f ω ∂W.conditioned Q ((A ∩ E) ∩ R)) = a) :
    ∀ᵐ ω ∂W.conditioned Q R, ω ∈ E → (W.conditioned Q R)[f | M] ω = a := by
  let : MeasurableSpace (Experiment α ι) := Prod.instMeasurableSpace
  have := W.conditioned_prob Q hR
  have h₁ := W.gate_expectation Q hR hm (hm _ he) hf hb (ae_of_all _ hbf) h
  have h₂ := condExp_indicator hi he
  have h₃ := condExp_indicator (integrable_const (μ := W.conditioned Q R) (1:ℝ)) he
  rw [condExp_const hm] at h₃
  filter_upwards [h₁,h₂,h₃] with ω hh ht hu hω
  rw [ht,hu,indicator_of_mem hω,indicator_of_mem hω,mul_one] at hh
  exact hh

/-- All moments are conditional on the branch R and the information M
immediately before a query. Outside the running set E the trial may use
any integrable continuation of the residual. -/
theorem pivot_moments_ae {R E : Set (Experiment α ι)} (hR : 0 < (W.random Q ι).real R)
    {M : MeasurableSpace (Experiment α ι)}
    (hm : M ≤ (Prod.instMeasurableSpace : MeasurableSpace (Experiment α ι)))
    {g : ℝ} {j m : ℕ} (hg : 0 < g) (hs : g ≤ 1/2)
    (hj : startDepth g ≤ j) (hj' : 2*j ≤ m)
    (pivot : Experiment α ι → ι) (ξ : Experiment α ι → ℝ)
    (he : ∀ i, MeasurableSet[M] {ω | ω ∈ E ∧ pivot ω = i})
    (hf : Measurable[Prod.instMeasurableSpace] ξ)
    (hi : Integrable ξ (W.conditioned Q R))
    (hi' : Integrable (fun ω => ξ ω ^ 2) (W.conditioned Q R))
    {B : ℝ} (hb : 0 ≤ B) (hsize : ∀ ω ∈ E, |ξ ω| ≤ B)
    (hx : ∀ᵐ ω ∂W.random Q ι, ω ∈ R → ω ∈ E → ξ ω = W.reveal.clearing g (j-startDepth g) (seeds (pivot ω) ω))
    (hbefore : ∀ i A, MeasurableSet[M] A →
      Before i (j-startDepth g) ((A ∩ {ω | ω ∈ E ∧ pivot ω = i}) ∩ R)) :
    (∀ ω ∈ E, |ξ ω| ≤ B) ∧
    0 ≤ height g m / level g j m ∧ height g m / level g j m ≤ 4 * level g j m ∧
    ∀ᵐ ω ∂W.conditioned Q R, ω ∈ E →
      (W.conditioned Q R)[ξ | M] ω = 0 ∧
      (W.conditioned Q R)[fun z => ξ z ^ 2 | M] ω = level g j m - height g m := by
  let : MeasurableSpace (Experiment α ι) := Prod.instMeasurableSpace
  have hη : 0 ≤ height g m := by unfold height; positivity
  refine ⟨hsize,div_nonneg hη (level_pos hg _ _).le,
    clearing_ratio hg (by linarith) hj hj',?_⟩
  let G := fun i => {ω | ω ∈ E ∧ pivot ω = i}
  have pair (i : ι) (A : Set (Experiment α ι)) (ha : MeasurableSet[M] A)
      (hp : 0 < (W.random Q ι).real ((A ∩ G i) ∩ R)) :
      (∫ ω, ξ ω ∂W.conditioned Q ((A ∩ G i) ∩ R)) = 0 ∧
      (∫ ω, ξ ω ^ 2 ∂W.conditioned Q ((A ∩ G i) ∩ R)) = residual g (j-startDepth g) := by
    have hh := hbefore i A ha
    have hξ : ξ =ᵐ[W.conditioned Q ((A ∩ G i) ∩ R)]
        fun ω => W.reveal.clearing g (j-startDepth g) (seeds i ω) := by
      unfold conditioned
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem hh.1,ae_restrict_of_ae hx] with ω hω hxω
      rw [hxω hω.2 hω.1.2.1,hω.1.2.2]
    have h := W.selected_clearing Q hp hh g
    exact ⟨(integral_congr_ae hξ).trans h.1,
      (integral_congr_ae (hξ.pow_const 2)).trans h.2⟩
  have hh (i : ι) : ∀ᵐ ω ∂W.conditioned Q R, ω ∈ G i →
      (W.conditioned Q R)[ξ | M] ω = 0 ∧
      (W.conditioned Q R)[fun z => ξ z ^ 2 | M] ω = residual g (j-startDepth g) := by
    have h₀ := W.selected_at_gate Q hR hm (he i) hf hi hb
      (fun ω hω => hsize ω hω.1) (a := 0) (fun A ha hp => (pair i A ha hp).1)
    have h₂ := W.selected_at_gate Q hR hm (he i) (hf.pow_const 2) hi'
      (sq_nonneg B) (fun ω hω => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsize ω hω.1) _) (a := residual g (j-startDepth g))
      (fun A ha hp => (pair i A ha hp).2)
    filter_upwards [h₀,h₂] with ω hzero htwo hω
    exact ⟨hzero hω,htwo hω⟩
  filter_upwards [ae_all_iff.mpr hh] with ω hw hω
  rw [level,add_sub_cancel_right]
  exact hw (pivot ω) ⟨hω,rfl⟩

theorem pivot_moments {R E : Set (Experiment α ι)} (hR : 0 < (W.random Q ι).real R)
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
      Before i (j-startDepth g) ((A ∩ {ω | ω ∈ E ∧ pivot ω = i}) ∩ R)) :
    (∀ ω ∈ E, |ξ ω| ≤ Realization.allowance W.C (level g j m)) ∧
    0 ≤ height g m / level g j m ∧ height g m / level g j m ≤ 4 * level g j m ∧
    ∀ᵐ ω ∂W.conditioned Q R, ω ∈ E →
      (W.conditioned Q R)[ξ | M] ω = 0 ∧
      (W.conditioned Q R)[fun z => ξ z ^ 2 | M] ω = level g j m - height g m := by
  let : MeasurableSpace (Experiment α ι) := Prod.instMeasurableSpace
  have hη : 0 ≤ height g m := by unfold height; positivity
  have hle : height g m ≤ residual g (j-startDepth g) := by
    rw [height_eq (by omega : startDepth g ≤ m)]
    exact residual_antitone g (Nat.sub_le_sub_right (by omega : j ≤ m) _)
  let B := Realization.allowance W.C (level g j m)
  have hb : 0 ≤ B := by unfold B Realization.allowance; have := W.pos; positivity
  have hsize (ω) (hω : ω ∈ E) : |ξ ω| ≤ B := by
    rw [hx ω hω]
    exact W.reveal.clearing_bound W.pos hg hs hη hle _
  exact W.pivot_moments_ae Q hR hm hg hs hj hj' pivot ξ he hf hi hi' hb hsize
    (ae_of_all _ fun ω _ => hx ω) hbefore

end Anderson.Split
