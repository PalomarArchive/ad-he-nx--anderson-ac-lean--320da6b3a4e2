module

public import AndersonAC.AgentS6Construct.Construct
public import General.ConcreteLayoutMinor

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial data for a stopped trial before any of the clearing tails are opened. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Rescue
open MeasureTheory AndersonAC.S6

structure Input (ι Ω : Type) [Fintype ι] [mΩ : MeasurableSpace Ω] where
  core : Finset ι
  order : ι ≃ Fin (Fintype.card ι)
  t : ℝ
  c : ℝ
  K : ℝ
  L : ℝ
  M0 : Ω → Matrix ι ι ℝ
  r : Ω → ι → ℂ
  ξ : ι → Ω → ℝ
  F0 : MeasurableSpace Ω
  hF : F0 ≤ mΩ
  ht : 0 < t
  hL : 0 < L
  hl : leverageScale t < 2
  hN : 1 ≤ heatLimit t
  hM : ∀ ω, (M0 ω).IsSymm
  hr : ∀ ω, BroadBounds c K (r ω)
  hM0 : Measurable[F0] M0
  hr0 : Measurable[F0] r
  hξ : ∀ i, Measurable[mΩ] (ξ i)
  hbound : ∀ i ω, |ξ i ω| ≤ L

namespace Input
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (D : Input ι Ω)

omit [MeasurableSpace Ω] in
private theorem matrix_strongly {m : MeasurableSpace Ω} {f : Ω → Matrix ι ι ℝ}
    (h : Measurable f) : StronglyMeasurable f := by
  have hf : Measurable (fun ω => (Matrix.of.symm (f ω) : ι → ι → ℝ)) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h.eval_matrix
  have hc : Continuous (fun v : ι → ι → ℝ => Matrix.of v) := continuous_id
  simpa using hc.comp_stronglyMeasurable hf.stronglyMeasurable

theorem strongly_M0 : StronglyMeasurable[D.F0] D.M0 := matrix_strongly D.hM0

theorem strongly_r : StronglyMeasurable[D.F0] D.r :=
  AndersonAC.AgentS6Construct.stronglyMeasurable_of_measurable' D.F0 D.hr0

variable [DecidableEq ι] [MeasurableSpace ι]

abbrev trial := StoppedTrial D.core D.t D.r (fun ω => activeInverse (D.M0 ω) D.t (D.r ω)) D.order

structure Realizes (q : D.trial) : Prop where
  initial : q.history 0 = D.F0
  matrix : ∀ ω (i j : ↥(q.state 0 ω).active), (q.state 0 ω).M i j = D.M0 ω i j
  queries : ∀ k, q.history (k+1) ≤ q.history k ⊔
    MeasurableSpace.comap (fun ω => D.ξ (q.pivot k ω) ω) (borel ℝ)
  bounded : ∀ k ω, |q.residual k ω| ≤ D.L
  values : ∀ ω k, k < q.stop ω →
    (∀ T ⊆ (Finset.range (k+1)).image (fun n => q.pivot n ω),
      Partial.unitAt (D.M0 ω) (fun x => D.ξ x ω) T) →
    q.residual k ω = D.ξ (q.pivot k ω) ω
  outcome : ∀ k, ∃ f : Ω → TrialOutcome, Measurable[q.history k] f ∧
    ∀ ω, q.stop ω = k → q.outcome ω = f ω

end Input
end Anderson.Scheduling.Schedule.Replay.Rescue
