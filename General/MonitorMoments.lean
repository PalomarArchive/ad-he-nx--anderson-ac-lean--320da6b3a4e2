module

public import General.MomentTransfer

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Portions adapted from Yao Xu, anderson-ac-lean4, Apache 2.0.
   The numerical monitor estimates apply to variable moments and no binary sampler. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]

/-- The state and deterministic comparison data are held fixed while the
sitewise laws range over all measures obeying the current moment constraints. -/
def Universal (t σ U C4 Cfam : ℝ) (sk : S45.State L) (S cols : Finset L)
    (B : Matrix L H ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : L → Ω → ℝ),
    (∀ v ∈ S, S45.MomentLaw μ σ U (ξ v)) → S45.FamilyTable μ t C4 Cfam sk S cols B ξ

variable {t σ U C4 Cfam : ℝ} {sk : S45.State L} {S cols : Finset L} {B : Matrix L H ℝ}

theorem Universal.test (h : Universal t σ U C4 Cfam sk S cols B)
    (hv : 0 ≤ σ) (hU : 1 ≤ U) :
    S45.FamilyTable (Measure.pi fun _ : L => twoPoint σ) t C4 Cfam sk S cols B
      (fun v ω => ω v) :=
  h (L → ℝ) _ _ fun v _ =>
    momentLaw_pi_a2 (fun _ : L => twoPoint σ) v (momentLaw_twoPoint hv hU) le_rfl

theorem Universal.marginals (h : Universal t σ U C4 Cfam sk S cols B)
    (ρ : L → Measure ℝ) [∀ v, IsProbabilityMeasure (ρ v)]
    (hmom : ∀ v ∈ S, S45.MomentLaw (ρ v) σ U id) :
    S45.FamilyTable (Measure.pi ρ) t C4 Cfam sk S cols B (fun v ω => ω v) :=
  h (L → ℝ) _ _ fun v hv => momentLaw_pi_a2 ρ v (hmom v hv) le_rfl

end AndersonAC.Monitor
