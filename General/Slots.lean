module

public import General.Gated
public import General.LogBound
public import AndersonAC.S45.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The retained-event computation supplies both moment fields in the
finite sweep's UniformSlotLaw, with the enlarged logarithmic constant. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds Filter Scales AndersonAC.S45
open scoped ENNReal

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem slot_law (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Experiment α ι)))
    (N k : ℕ) (t B : ℝ) (run : ℕ → Experiment α ι → Bool)
    (remaining : ℕ → Experiment α ι → Finset ι) (slot : ℕ → Experiment α ι → ι)
    (f : Stream → ℝ) (hm : CenteredAt k f t) (hb : ∀ u, |f u| ≤ B * Real.sqrt t)
    (hr : ∀ j < N, @Measurable _ Bool (ℱ j) ⊤ (run j))
    (hrem : ∀ j < N, @Measurable _ (Finset ι) (ℱ j) ⊤ (remaining j))
    (hs : ∀ j < N, @Measurable _ ι (ℱ (j+1)) ⊤ (slot j))
    (hξ : ∀ j < N, Measurable[ℱ (j+1)] (fun ω => f (seeds (slot j ω) ω)))
    (hn : ∀ j < N, ∀ ω, run j ω = true → (remaining j ω).Nonempty)
    (hsel : ∀ j < N, ∀ i, ∀ A, MeasurableSet[ℱ j] A →
      Before i k (A ∩ {ω | run j ω = true ∧ slot j ω = i}))
    (hu : ∀ j < N, ∀ i,
      (W.random Q ι)[fun ω => if run j ω = true ∧ slot j ω = i then (1:ℝ) else 0 | ℱ j]
        =ᵐ[W.random Q ι] fun ω =>
          if run j ω = true ∧ i ∈ remaining j ω then 1 / (remaining j ω).card else 0) :
    UniformSlotLaw (W.random Q ι) ℱ N t B run remaining slot
      (fun j ω => f (seeds (slot j ω) ω)) where
  run_predictable := hr
  remaining_measurable := hrem
  slot_adapted := hs
  scalar_adapted := hξ
  nonempty := hn
  bounded := fun _ _ => ae_of_all _ fun _ _ => hb _
  uniform := hu
  mean := by
    intro j hj i
    have h := W.conditional_slot Q (ℱ.le j) (run j) (slot j) i k (hsel j hj i)
      hm.integrable hm.mean
    filter_upwards [h] with ω hω
    exact hω.trans (zero_mul _)
  variance := by
    intro j hj i
    have h := W.conditional_slot Q (ℱ.le j) (run j) (slot j) i k (hsel j hj i)
      hm.square hm.variance
    filter_upwards [h, hu j hj i] with ω hω hω'
    refine hω.trans ?_
    rw [hω']
    split <;> simp [div_eq_mul_inv]

def loss (C t : ℝ) := 2 * C * (1 + Real.log t⁻¹)^2

theorem ordinary_envelope {g η : ℝ} (hg : 0 < g) (hs : g ≤ 1/2) (k : ℕ)
    (hη : 0 ≤ η) (hle : η ≤ Scales.residual g k) (u : Stream) :
    |W.reveal.ordinary g η k u| ≤
      loss W.C (Scales.residual g k + η) * Real.sqrt (Scales.residual g k + η) := by
  refine (W.reveal.ordinary_bound W.pos hg hs hη hle u).trans_eq ?_
  unfold loss Realization.allowance
  ring

/-- The unconditioned form consumed by the one-port estimates. -/
theorem ordinary_moment {g η : ℝ} (hg : 0 < g) (hs : g ≤ 1/2) (k : ℕ)
    (hη : 0 ≤ η) (hle : η ≤ Scales.residual g k) :
    MomentLaw streamLaw (Scales.residual g k + η) (loss W.C (Scales.residual g k + η))
      (W.reveal.ordinary g η k) := by
  have hc := W.reveal.ordinary_input hg k hη hle
  refine ⟨hc.measurable,?_,?_,ae_of_all _ (W.ordinary_envelope hg hs k hη hle)⟩
  · rw [← integral_condExp (past_le k),integral_congr_ae hc.mean]
    simp
  · rw [← integral_condExp (past_le k),integral_congr_ae hc.variance]
    simp

end Anderson.Split
