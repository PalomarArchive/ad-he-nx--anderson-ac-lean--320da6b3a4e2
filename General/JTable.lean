module

public import General.GammaTable
public import AndersonAC.S45.JFourthProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Signed means and both square stacks of the kernel correction, for a
possibly deficient variance. The envelopes are polynomial and explicit. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open Anderson.Sharp Anderson.LogLoss MeasureTheory S45 Matrix
open scoped Matrix.Norms.L2Operator

variable {P Ω : Type} [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
variable {C A t L v : ℝ} {Λ W : Form P} {s : State P}
variable (h : Inputs C A t L v s Λ W)
include h

theorem Inputs.env_pos : 0 < envelope C A * L :=
  one_pos.trans_le (one_le_mul_of_one_le_of_one_le h.major.1 h.size)

theorem Inputs.cost : 60*(2*C+A)^5*L + 4*(2*C+A) ≤ envelope C A * L :=
  (le_add_of_nonneg_right h.positive.le).trans h.major.2

theorem Inputs.kernel_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset P) (ξ : P → Ω → ℝ) (hl : ∀ x ∈ S, MomentLaw μ v L (ξ x)) :
    ‖∑ x ∈ S, ∫ ω, Jinc t s x (ξ x ω) ∂μ‖ ≤
      matrixMeanCost C A (envelope C A * L) (envelope C A * L) * power t S45.beta := by
  refine J_mean_explicit μ h.constant h.positive h.env_pos h.env_pos h.pre h.rows
    h.diagonal S ξ (fun x hx => (hl x hx).measurable) ?_
    (fun x hx => h.mean μ x _ (hl x hx)) ?_
  · intro x hx
    filter_upwards [(hl x hx).bounded] with ω hw
    exact (h.pathwise x hw).2
  · intro x hx
    exact (h.statistics μ x _ (hl x hx)).second.trans
      (mul_le_mul_of_nonneg_right h.cost (Real.sqrt_nonneg _))

theorem Inputs.kernel_stacks (S : Finset P) (z : P → ℝ)
    (hz : ∀ x ∈ S, |z x| ≤ L * Real.sqrt v) (u : P → ℂ) :
    (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u)) +
    (∑ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u)) ≤
      (2 * matrixStackCost A (envelope C A * L)) * power t (delta / 2) * l2sq u := by
  have b (w : P → ℂ) := J_stack_explicit h.constant h.positive h.env_pos h.pre
    h.rows h.diagonal S z w (fun x hx => (h.pathwise x (hz x hx)).2)
  have he : (∑ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u)) =
      ∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ (fun j => star (u j))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Jinc_eq_model]
    exact Jmodel_adjoint_l2sq (s.h t) x _ _ _
      (fun i j => State_h_symm s t h.pre.symmetric i j)
  rw [he]
  refine (add_le_add (b u) (b (fun j => star (u j)))).trans_eq ?_
  have hu : l2sq (fun j => star (u j)) = l2sq u := by simp [l2sq]
  rw [hu]
  ring

theorem Inputs.row_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S cols : Finset P) (ξ : P → Ω → ℝ) (hl : ∀ x ∈ S, MomentLaw μ v L (ξ x))
    (i : P) :
    |∑ x ∈ S, ∫ ω, fourthProxy t s cols i x (ξ x ω) ∂μ| ≤
      fourthCost C A (envelope C A * L) (envelope C A * L) * power t kappa * rowCap t := by
  refine fourth_mean_explicit μ h.constant h.positive h.env_pos h.env_pos h.pre h.rows
    S cols ξ i (fun x hx => (hl x hx).measurable) ?_
      (fun x hx => h.mean μ x _ (hl x hx))
  intro x hx
  filter_upwards [(hl x hx).bounded] with ω hw
  exact (h.pathwise x hw).2

end AndersonAC.AgentS45.Logarithmic
