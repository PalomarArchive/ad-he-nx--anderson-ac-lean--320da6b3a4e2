module

public import General.GateExpectation

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! When a slot is chosen uniformly, only the scalar law on the actual
firing event is needed. The slot labels can differ from the site labels. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set AndersonAC.S45
open scoped ENNReal

variable {α ι I : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable [Fintype I] [DecidableEq I]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem selected_slot_law {R : Set (Experiment α ι)} (hR : 0 < (W.random Q ι).real R)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Experiment α ι)))
    (N : ℕ) {v L : ℝ} (hL : 0 ≤ L)
    (run : ℕ → Experiment α ι → Bool) (remaining : ℕ → Experiment α ι → Finset I)
    (slot : ℕ → Experiment α ι → I) (ξ : ℕ → Experiment α ι → ℝ)
    (hr : ∀ j < N, @Measurable _ Bool (ℱ j) ⊤ (run j))
    (hrem : ∀ j < N, @Measurable _ (Finset I) (ℱ j) ⊤ (remaining j))
    (hs : ∀ j < N, @Measurable _ I (ℱ (j+1)) ⊤ (slot j))
    (hξ : ∀ j < N, Measurable[ℱ (j+1)] (ξ j))
    (hn : ∀ j < N, ∀ ω, run j ω = true → (remaining j ω).Nonempty)
    (hsel : ∀ j < N, ∀ i, ∀ A, MeasurableSet[ℱ j] A →
      let S := (A ∩ {ω | run j ω = true ∧ slot j ω = i}) ∩ R
      0 < (W.random Q ι).real S → MomentLaw (W.conditioned Q S) v L (ξ j))
    (hu : ∀ j < N, ∀ i,
      (W.conditioned Q R)[fun ω => if run j ω = true ∧ slot j ω = i then (1:ℝ) else 0 | ℱ j]
        =ᵐ[W.conditioned Q R] fun ω =>
          if run j ω = true ∧ i ∈ remaining j ω then 1 / (remaining j ω).card else 0) :
    UniformSlotLaw (W.conditioned Q R) ℱ N v L run remaining slot ξ := by
  let E (j : ℕ) (i : I) := {ω | run j ω = true ∧ slot j ω = i}
  have he (j : ℕ) (hj : j < N) (i : I) : MeasurableSet (E j i) := by
    exact (ℱ.le j _ (hr j hj (t := {true}) trivial)).inter
      (ℱ.le (j+1) _ (hs j hj (t := {i}) trivial))
  have hb (j : ℕ) (hj : j < N) (i : I) :
      ∀ᵐ ω ∂W.conditioned Q R, ω ∈ E j i → |ξ j ω| ≤ L * Real.sqrt v := by
    apply W.subevent_ae Q (he j hj i)
    have h := hsel j hj i Set.univ MeasurableSet.univ
    simp only [Set.univ_inter] at h
    exact fun hp => (h hp).bounded
  have hxi (j : ℕ) (hj : j < N) : Measurable (ξ j) :=
    (hξ j hj).mono (ℱ.le _) le_rfl
  have hf (j : ℕ) (i : I) (f : Experiment α ι → ℝ) :
      (fun ω => if run j ω = true ∧ slot j ω = i then f ω else 0) = (E j i).indicator f := by
    funext ω
    by_cases ho : run j ω = true ∧ slot j ω = i
    · exact (if_pos ho).trans (indicator_of_mem (show ω ∈ E j i from ho) f).symm
    · exact (if_neg ho).trans (indicator_of_notMem (show ω ∉ E j i from ho) f).symm
  refine ⟨hr,hrem,hs,hξ,hn,?_,hu,?_,?_⟩
  · intro j hj
    filter_upwards [ae_all_iff.mpr (hb j hj)] with ω hw
    exact fun h => hw (slot j ω) ⟨h,rfl⟩
  · intro j hj i
    have hh := W.gate_expectation Q hR (ℱ.le j) (he j hj i) (hxi j hj)
      (mul_nonneg hL (Real.sqrt_nonneg _)) (hb j hj i) (a := 0)
      (fun A hA hp => (hsel j hj i A hA hp).mean)
    rw [hf j i (ξ j)]
    filter_upwards [hh] with ω hω
    exact hω.trans (zero_mul _)
  · intro j hj i
    have hb2 : ∀ᵐ ω ∂W.conditioned Q R, ω ∈ E j i → |(ξ j ω)^2| ≤ (L * Real.sqrt v)^2 := by
      filter_upwards [hb j hj i] with ω hω
      intro hw
      rw [← sq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hω hw) _
    have hh := W.gate_expectation Q hR (ℱ.le j) (he j hj i) ((hxi j hj).pow_const 2)
      (sq_nonneg _) hb2 (a := v) (fun A hA hp => (hsel j hj i A hA hp).variance)
    rw [hf j i (fun ω => (ξ j ω)^2)]
    have hu' := hu j hj i
    rw [hf j i (fun _ => 1)] at hu'
    filter_upwards [hh,hu'] with ω hω hω'
    refine hω.trans ?_
    rw [hω']
    split <;> simp [div_eq_mul_inv]

end Anderson.Split
