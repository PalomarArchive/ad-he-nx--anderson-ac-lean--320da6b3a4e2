module

public import General.LogTrial
public import General.TrialCost
public import AndersonAC.S45.TrialInputsFinal

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The ordered, stopped trial with logarithmic losses. The bound is
uniform over the probability space, filtration and horizon. -/
noncomputable section
namespace Anderson.LogLoss
open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder
open AndersonAC AndersonAC.S45 AndersonAC.AgentS45

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {s M : ℕ} {t B : ℝ}

def crosses (a : OrderedRawBounds μ ℱ s M t B) : Set Ω :=
  {ω | ∃ i N, monitorBudget t (a.kind i) < ‖partialSum (a.raw i) N ω‖}

theorem norm_eq_of_heq {n m : ℕ} (h : n = m)
    (f : ℕ → Ω → CMat (Fin n)) (g : ℕ → Ω → CMat (Fin m))
    (hf : ∀ k ω, HEq (f k ω) (g k ω)) (N : ℕ) (ω : Ω) :
    ‖partialSum f N ω‖ = ‖partialSum g N ω‖ := by
  subst m
  have he : f = g := funext fun k => funext fun x => eq_of_heq (hf k x)
  rw [he]

theorem raw_trial (d k : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ > 0, ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (s M : ℕ) (t : ℝ) (a : OrderedRawBounds μ ℱ s M t (C * logFactor t^k))
    (failure : Set Ω), 0 < t → t < t₀ → 0 < M →
    (M : ℝ) ≤ C * logFactor t^k * power t (-6 * (d : ℝ)) →
    (∑ i, (a.dimension i : ℝ)) ≤ C * logFactor t^k * power t (-6 * (d : ℝ)) →
    failure ⊆ crosses a →
    μ failure ≤ ENNReal.ofReal (Real.exp (-power t (-eta))) := by
  obtain ⟨u,hu,h⟩ := variable_trial d
  obtain ⟨v,hv,hv'⟩ := Metric.mem_nhdsWithin_iff.mp (eventual_cost d k hC)
  refine ⟨min 1 (min u v),lt_min zero_lt_one (lt_min hu hv),?_⟩
  intro Ω mΩ μ _ ℱ s M t a F ht hsmall hM hm hd hf
  rw [lt_min_iff,lt_min_iff] at hsmall
  obtain ⟨hb,hcost⟩ := hv' (a := t)
    ⟨by rw [Metric.mem_ball, Real.dist_eq,sub_zero, abs_of_pos ht]; exact hsmall.2.2,ht⟩
  obtain ⟨b,hk,he,hr⟩ := ordered_trial_inputs_explicit conditionalCenteringFixed_proof
    d _ hb Ω μ ℱ s M t a ht hsmall.1 hM hm hd
  refine h Ω μ ℱ s t _ b F ht hsmall.2.1 (trialCost_lower hb d) hcost ?_
  intro ω hω
  obtain ⟨i,N,hN⟩ := hf hω
  refine ⟨i,N,?_⟩
  rw [hk,norm_eq_of_heq (congrFun he i) _ _ (hr i)]
  exact hN

end Anderson.LogLoss
