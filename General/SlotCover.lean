module

public import General.RawCover
public import AndersonAC.S45.RawBoundsProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Produce a valid conditional monitor from a uniform ordered slot
and the three one-step bounds. The slot variance need not equal t. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Matrix AndersonAC.S45 AndersonAC.AgentS45 Anderson.LogLoss
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

private theorem eq_partial_norm {Ω : Type} {n m : ℕ} (h : n = m)
    (f : ℕ → Ω → CMat (Fin n)) (g : ℕ → Ω → CMat (Fin m))
    (hf : ∀ k ω, HEq (f (k+1) ω) (g (k+1) ω)) (N : ℕ) (ω : Ω) :
    ‖partialSum f N ω‖ = ‖partialSum g N ω‖ := by
  subst m
  unfold partialSum
  exact congrArg norm (Finset.sum_congr rfl fun k _ => eq_of_heq (hf k ω))

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem cover_of_slots {A F : Set (Experiment α ι)} (hp : 0 < (W.random Q ι).real A)
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Experiment α ι)))
    (n s M D r : ℕ) (t H v L : ℝ) (kind : Fin s → MonitorKind) (dim : Fin s → ℕ)
    (run : ℕ → (Experiment α ι) → Bool) (remaining : ℕ → (Experiment α ι) → Finset (Fin n))
    (slot : ℕ → (Experiment α ι) → Fin n) (ξ : ℕ → (Experiment α ι) → ℝ)
    (eval : ∀ i : Fin s, ℕ → (Experiment α ι) → Fin n → ℝ → CMat (Fin (dim i)))
    (hscale : 0 < t ∧ t < 1) (hC : 1 ≤ H * logFactor t^r)
    (hlaw : UniformSlotLaw (W.conditioned Q A) ℱ M v L run remaining slot ξ)
    (hcount : ∀ k < M, ∀ ω, run k ω = true → (remaining k ω).card = M - k)
    (hmeas : ∀ i k x, @StronglyMeasurable ((Experiment α ι) × ℝ) (CMat (Fin (dim i))) _
      ((ℱ k).prod (borel ℝ)) (fun a => eval i k a.1 x a.2))
    (hherm : ∀ i k ω x z, (eval i k ω x z).IsHermitian)
    (hmean : ∀ i k, k < M → ∀ ω, run k ω = true →
      ∀ (ρ : Fin n → Measure ℝ), (∀ x, IsProbabilityMeasure (ρ x)) →
      (∀ x ∈ remaining k ω, MomentLaw (ρ x) v L id) →
      ‖∑ x ∈ remaining k ω, ∫ z, eval i k ω x z ∂(ρ x)‖ ≤
        (H * logFactor t^r) * monitorBias t (kind i) / logFactor t)
    (hstack : ∀ i k, k < M → ∀ ω, run k ω = true → ∀ z : Fin n → ℝ,
      (∀ x ∈ remaining k ω, |z x| ≤ L * Real.sqrt v) →
      (∑ x ∈ remaining k ω, (eval i k ω x (z x))^2) ≤
        ((H * logFactor t^r) * monitorVariance t (kind i) / logFactor t) • (1 : CMat (Fin (dim i))))
    (hjump : ∀ i k, k < M → ∀ ω, run k ω = true → ∀ x ∈ remaining k ω,
      ∀ z, |z| ≤ L * Real.sqrt v → ‖eval i k ω x z‖ ≤ (H * logFactor t^r) * monitorJump t (kind i))
    (hM : 0 < M) (hm : (M : ℝ) ≤ H * logFactor t^r * power t (-6 * (D : ℝ)))
    (hd : (∑ i, (dim i : ℝ)) ≤ H * logFactor t^r * power t (-6 * (D : ℝ)))
    (hfail : ∀ ω ∈ A ∩ F, ∃ i N, monitorBudget t (kind i) <
      ‖partialSum (rawOf (M := M) run slot ξ eval i) N ω‖) :
    W.RawCover Q D r H t A F := by
  haveI := W.conditioned_prob Q hp
  obtain ⟨a,hk,he,hr⟩ := ordered_raw_bounds_separate (W.conditioned Q A) ℱ n s M
    t _ v L kind dim run remaining slot ξ eval hscale hC hlaw hcount hmeas hherm
    hmean hstack hjump
  refine ⟨ℱ,s,M,a,hM,hm,by rw [he]; exact hd,?_⟩
  intro ω hω
  obtain ⟨i,N,hN⟩ := hfail ω hω
  refine ⟨i,N,?_⟩
  rw [hk,eq_partial_norm (congrFun he i) _ (rawOf (M := M) run slot ξ eval i)
    (fun k x => hr i k x)]
  exact hN

end Anderson.Split
