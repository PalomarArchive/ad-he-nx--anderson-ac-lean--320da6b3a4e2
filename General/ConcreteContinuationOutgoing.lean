module

public import General.ConcreteContinuationReserve
public import General.ConcreteContinuationEnergy
public import AndersonAC.S45.EndpointAssembly
public import AndersonAC.S45.PrefixPrestateProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Identification of the reserve frame with an ordinary damped state.
The row norm of the inverse kernel passes unchanged, and the inverse
energy acquires exactly one factor of the remaining damping fraction. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {D : SplitSweep I} {C : ℝ}

theorem positive_quarter {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = power x (1/4) := by
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx,AgentS45.power_rpow]
  norm_num

namespace Physical
variable (h : D.Physical C)
include h

theorem theta_pos : 0 < D.θ := by linarith [h.range.1]

theorem reindexed :
    AgentS45.State.reindex D.reserveEquiv (D.current ∅) =
      (PortMap.mk id (fun _ : I => power D.θ (1/4))).liftState D.outgoing := by
  have hw : D.weight true = power D.θ (1/4) := positive_quarter h.theta_pos.le
  unfold AgentS45.State.reindex PortMap.liftState
  congr 1
  · apply Matrix.ext
    intro i j
    change (D.live ∅).g (i,true) (j,true) = _ * _ * D.finish⁻¹ i j
    rw [D.entry (D.keep_true i) (D.keep_true j),D.full_empty]
    dsimp only
    rw [hw]
  · funext i
    change D.ref (i,true) = _
    simp [ref,hw,outgoing]

theorem reserve_D :
    ((D.current ∅).D D.t).submatrix D.reserveEquiv D.reserveEquiv =
      D.θ • D.outgoing.D (D.θ * D.t) := by
  rw [← AgentS45.State.reindex_D,h.reindexed]
  exact (AgentS45.reserve_scaling_proof _ _ _ h.theta_pos).2.1

theorem reserve_X (y : I → ℝ) :
    D.θ * (D.current ∅).X D.t (y ∘ D.reserveEquiv.symm) =
      D.outgoing.X (D.θ * D.t) y := by
  rw [State.X,← AgentS45.dualForm_submatrix D.reserveEquiv,← AgentS45.State.reindex_D,h.reindexed]
  exact (AgentS45.reserve_scaling_proof _ _ _ h.theta_pos).2.2 y

theorem reserve_P :
    D.outgoing.P (D.θ * D.t) = ((D.current ∅).P D.t).submatrix D.reserveEquiv D.reserveEquiv := by
  have hk : 1 - D.outgoing.K (D.θ * D.t) =
      (1 - (D.current ∅).K D.t).submatrix D.reserveEquiv D.reserveEquiv := by
    change 1 - D.outgoing.K (D.θ * D.t) =
      (1 : CMat (D.live ∅).live).submatrix D.reserveEquiv D.reserveEquiv -
      ((D.current ∅).K D.t).submatrix D.reserveEquiv D.reserveEquiv
    rw [← AgentS45.State.reindex_K,h.reindexed,State.K,State.K,
      (AgentS45.reserve_scaling_proof D.outgoing _ _ h.theta_pos).1]
    simp
  rw [State.P,hk,Matrix.inv_submatrix_equiv]
  rfl

theorem outgoing_rowNorm :
    rowNorm (D.outgoing.P (D.θ * D.t)) ≤ rowNorm ((D.current ∅).P D.t) := by
  rw [h.reserve_P,rowNorm,rowNorm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have he : l1 ((((D.current ∅).P D.t).submatrix D.reserveEquiv D.reserveEquiv) i) =
      l1 (((D.current ∅).P D.t) (D.reserveEquiv i)) :=
    Fintype.sum_equiv D.reserveEquiv _ _ (fun j => rfl)
  rw [he]
  exact norm_le_pi_norm (fun j => l1 (((D.current ∅).P D.t) j)) (D.reserveEquiv i)

theorem outgoing_constant (he : constantKernel ((D.current ∅).D D.t)) :
    constantKernel (D.outgoing.D (D.θ * D.t)) := by
  have hc := AgentS45.PrefixPrestate.constantKernel_submatrix D.reserveEquiv _ he
  rw [h.reserve_D] at hc
  let M := D.outgoing.D (D.θ * D.t)
  have heq (x : I → ℝ) : qform (D.θ • M) x = D.θ * qform M x := by
    simp [qform,Matrix.smul_mulVec,Finset.mul_sum,mul_left_comm]
  refine ⟨?_,?_,?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    exact mul_left_cancel₀ h.theta_pos.ne' (hc.1.apply i j)
  · intro x
    exact nonneg_of_mul_nonneg_right ((heq x) ▸ hc.2.1 x) h.theta_pos
  · intro x
    have hh := hc.2.2 x
    change qform (D.θ • M) x = 0 ↔ _ at hh
    rwa [heq,mul_eq_zero,or_iff_right h.theta_pos.ne'] at hh

theorem lifted_target (hs : D.Start) (he : constantKernel ((D.base Finset.univ).D D.t))
    (y : I → ℝ) (hy : neutral y) :
    D.θ * D.lifted.X D.t (reserveCharge y) =
      D.θ * (D.base Finset.univ).X D.t y + (1-D.θ) * (∑ i, y i ^ 2 / (D.r i).im ^ 2) := by
  have hm : D.portMap = splitPorts I D.θ := by
    unfold portMap splitPorts
    congr 1
    funext x
    exact positive_quarter (show 0 ≤ D.share x.2 by linarith [(h.share_bounds x.2).1])
  have ht := AgentS45.reserveTarget_of_dup AgentS45.duplication_holds I (D.base Finset.univ)
    D.t D.θ ⟨h.theta_pos,by linarith [h.range.2]⟩ hs.fixed h.base_pos he y hy
  rw [D.lifted_eq,hm]
  simp only [State.p,D.base_r] at ht
  exact ht

end Physical
end Anderson.Sweep.SplitSweep
