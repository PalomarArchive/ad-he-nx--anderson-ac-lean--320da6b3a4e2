module

public import General.Response

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A finite stopped schedule for one block. The scheduling probability
and adaptivity hypotheses are separate from freshness of the scalar. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Seeds Sharp AndersonAC.S45 Set
open scoped ENNReal

variable {α ι I : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable [Fintype I] [DecidableEq I]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

structure Protocol (R : Set (Experiment α ι)) (g v : ℝ) (j m M : ℕ) (I : Type)
    [Fintype I] [DecidableEq I] where
  filtration : Filtration ℕ (inferInstance : MeasurableSpace (Experiment α ι))
  run : ℕ → Experiment α ι → Bool
  remaining : ℕ → Experiment α ι → Finset I
  slot : ℕ → Experiment α ι → I
  ξ : ℕ → Experiment α ι → ℝ
  active : ∀ k < M, @Measurable _ Bool (filtration k) ⊤ (run k)
  known : ∀ k < M, @Measurable _ (Finset I) (filtration k) ⊤ (remaining k)
  position : ∀ k < M, @Measurable _ I (filtration (k+1)) ⊤ (slot k)
  observed : ∀ k < M, Measurable[filtration (k+1)] (ξ k)
  size : ∀ k < M, ∀ ω, run k ω = true → (remaining k ω).card = M-k
  choice : ∀ k < M, ∀ i,
    (W.conditioned Q R)[fun ω => if run k ω = true ∧ slot k ω = i then (1:ℝ) else 0 | filtration k]
      =ᵐ[W.conditioned Q R] fun ω =>
        if run k ω = true ∧ i ∈ remaining k ω then 1 / (remaining k ω).card else 0
  fresh : ∀ k < M, ∀ i, ∀ A, MeasurableSet[filtration k] A →
    let S := (A ∩ {ω | run k ω = true ∧ slot k ω = i}) ∩ R
    0 < (W.random Q ι).real S → W.Response Q g m S (ξ k) j v

variable {W Q} {R : Set (Experiment α ι)} {g v : ℝ} {j m M : ℕ}

theorem Protocol.law (T : W.Protocol Q R g v j m M I) (hR : MeasurableSet R)
    (hp : 0 < (W.random Q ι).real R) (hg : 0 < g) (hs : g ≤ 1/2)
    (hj : startDepth g ≤ j) (hm : j ≤ m) (ht : level g j m ≤ 1) :
    UniformSlotLaw (W.conditioned Q R) T.filtration M v
      (W.inputConstant * logFactor (level g j m)^2) T.run T.remaining T.slot T.ξ := by
  refine W.selected_slot_law Q hp T.filtration M (mul_nonneg
    (zero_le_one.trans W.inputConstant_ge) (sq_nonneg _)) T.run T.remaining T.slot T.ξ
    T.active T.known T.position T.observed ?_ ?_ T.choice
  · intro k hk ω hr
    apply Finset.card_pos.mp
    rw [T.size k hk ω hr]
    omega
  · intro k hk i A hA S hp'
    have hE : MeasurableSet {ω | T.run k ω = true ∧ T.slot k ω = i} :=
      (T.filtration.le k _ (T.active k hk (t := {true}) trivial)).inter
        (T.filtration.le (k+1) _ (T.position k hk (t := {i}) trivial))
    exact (T.fresh k hk i A hA hp').moment hg hs hj hm ht
      (((T.filtration.le k _ hA).inter hE).inter hR) hp'
      ((T.observed k hk).mono (T.filtration.le _) le_rfl)

end Anderson.Split
