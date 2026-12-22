module

public import General.StartBounds
public import AndersonAC.AgentS78.S45Join
public import AndersonAC.S45.SweepEndpointProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Transport of the homogeneous charge form and its inverse from the
whole torus to the ambient one-port state, with no change of index type. -/
noncomputable section
namespace Anderson.Sweep.Data
open MeasureTheory AndersonAC AndersonAC.S45 Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Data ι)

theorem initial_full :
    D.initialState.g = (D.B - Matrix.diagonal D.cost)⁻¹ := by
  have he : D.full Finset.univ = D.B - Matrix.diagonal D.cost := by
    simp [full,matrix]
  ext i j
  change mask Finset.univ (D.live Finset.univ).g i j = _
  rw [← he]
  simpa only [mask,pad,restrict,Finset.mem_univ,dif_pos,submatrix_apply] using
    D.live_entry (Finset.mem_univ i) (Finset.mem_univ j)

theorem initial_symm : D.initialState.g.IsSymm := by
  have h := D.symmetric.sub (Matrix.isSymm_diagonal D.cost)
  rw [D.initial_full]
  change ((D.B - Matrix.diagonal D.cost)⁻¹)ᵀ = _
  rw [Matrix.transpose_nonsing_inv,h.eq]

theorem initial_ward : D.initialState.ward D.t := by
  refine no_reserve_ward D.B D.r D.ξ D.t D.ht D.hermitian D.initialState rfl D.initial_symm ?_
  have he : D.full Finset.univ = D.B - Matrix.diagonal D.cost := by simp [full,matrix]
  rw [D.initial_full]
  change (D.B - Matrix.diagonal D.cost)⁻¹ * (D.B - Matrix.diagonal D.cost) = 1
  rw [← he]
  exact Matrix.nonsing_inv_mul _ ((D.unit Finset.univ).map Matrix.detMonoidHom)

theorem initial_energy {s : S78.Endpoint ι} (ha : s.active = Finset.univ)
    (hg : s.g = D.initialState.g) :
    S78.endpointEnergy s D.r D.t = qform (D.initialState.D D.t) := by
  funext f
  rw [AgentS78.S45_qform_D D.initialState D.t D.initial_symm D.initial_ward,
    S78.endpointEnergy, S78.wardEnergy,ha,S78.normalizedInverse,hg]
  rfl

theorem initial_dual {s : S78.Endpoint ι} (ha : s.active = Finset.univ)
    (hg : s.g = D.initialState.g) :
    S78.inverseEnergy s.active (S78.endpointEnergy s D.r D.t) = D.initialState.X D.t := by
  rw [D.initial_energy ha hg,ha]
  funext y
  unfold S78.inverseEnergy State.X dualForm
  congr 1
  ext a
  simp only [Set.mem_range,Set.mem_setOf_eq,eq_comm]

theorem initial_kernel {s : S78.Endpoint ι} (ha : s.active = Finset.univ)
    (hg : s.g = D.initialState.g)
    (h : S78.constantKernel s.active (S78.endpointEnergy s D.r D.t)) :
    constantKernel (D.initialState.D D.t) := by
  rw [D.initial_energy ha hg,ha] at h
  refine ⟨AgentS45.State.D_symm _ _ D.initial_symm,?_,?_⟩
  · intro f
    rw [AgentS78.S45_qform_D D.initialState D.t D.initial_symm D.initial_ward]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_)
    have hp (x : ι) : 0 < D.initialState.p x := D.hp.trans_le (D.lower x)
    have h₁ := hp i
    have h₂ := hp j
    positivity
  · intro f
    simpa only [Finset.mem_univ,forall_const] using h f

end Anderson.Sweep.Data
