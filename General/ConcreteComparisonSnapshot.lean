module

public import General.ConcreteComparisonRefresh
public import General.ConcreteTraceInitial
public import General.ConcreteComparisonRestart
public import General.ConcreteComparisonStartup
public import General.ConcreteDecayScale

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The terminal preliminary sweep, in ambient endpoint coordinates.
The unreset reference is still the constant solution of the free problem.
Only the accepted deletions contribute to its matrix. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep AndersonAC AgentS78 S78
open scoped Matrix.Norms.L2Operator

variable {d m : ℕ} (D : Data (Torus d m)) (L : Finset (Torus d m))

def actualState : S45.State L := (D.live L).state D.r

def snapshot : Endpoint (Torus d m) :=
  ⟨L, padM L (D.partialSchur L), padM L (actualState D L).g⟩

theorem snapshot_damped : IsDampedEndpoint (snapshot D L) D.r D.t := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    by_cases hi : i ∈ L
    · by_cases hj : j ∈ L
      · simp only [snapshot, padM, dite_eq_left hi, dite_eq_left hj]
        exact D.partialSchur_real L ⟨i,hi⟩ ⟨j,hj⟩
      · simp [snapshot,padM,hj]
    · simp [snapshot,padM,hi]
  · intro i j h
    change i ∉ L ∨ j ∉ L at h
    rcases h with hi | hj
    · simp [snapshot,padM,hi]
    · simp [snapshot,padM,hj]
  · let a := fun i : L => D.r i.val
    have hh := SolS78.real_symmetric_hermitian (D.partialSchur L) (D.partialSchur_real L)
    have hu := SolS78.damped_isUnit (D.partialSchur L) a D.t D.p hh D.ht D.hp
      (fun i => D.lower i.val)
    simp only [snapshot,padM_submatrix]
    have hi : (actualState D L).g = resetInverse (D.partialSchur L) a D.t :=
      D.partialSchur_inverse L
    rw [hi]
    exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

theorem snapshot_state :
    blockState (snapshot D L) D.r = ((D.live L).state D.r : S45.State L) := by
  change S45.State.mk (S45.restrict (padM L (actualState D L).g) L)
      (fun i : L => D.r i.val) = _
  rw [S45.restrict, padM_submatrix]
  rfl

theorem snapshot_norm : Kn (snapshot D L) D.t = ‖((D.live L).state D.r).K D.t‖ := by
  rw [Kn, normalizedInverse, snapshot]
  dsimp only
  rw [padM_squareKernel, norm_eq, norm_padM]
  rfl

variable {D L} {A J B : ℝ}

theorem snapshot_frozen
    (hn : L.Nonempty)
    (ht : Small J B D.t)
    (h : Eligible (D.partialSchur L) ((D.live L).state D.r) J D.t)
    (ho : D.SurvivorControl A L) :
    Frozen J D.t (snapshot D L) D.r := by
  let s := snapshot D L
  have hd := snapshot_damped D L
  refine ⟨hd,hn,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact h.broad ⟨i,hi⟩
  · intro i hi
    change ‖padM L (actualState D L).g i i - D.r i‖ ≤ _
    rw [padM_val L _ ⟨i,hi⟩ ⟨i,hi⟩]
    exact (h.diagonal ⟨i,hi⟩).trans ht.lag
  · rw [snapshot_norm]
    exact h.kernel.trans_lt (by norm_num)
  · intro i hi
    change rowFour ((Real.sqrt D.t : ℂ) • padM L (actualState D L).g) i < _
    rw [rowFour_smul_padM L _ _ ⟨i,hi⟩]
    have hr : rowFour ((Real.sqrt D.t : ℂ) • (actualState D L).g) ⟨i,hi⟩ ≤
        (1/2) * D.t ^ (1 + S78.delta) := h.rows ⟨i,hi⟩
    exact hr.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (Real.rpow_pos_of_pos D.ht _))
  · rw [snapshot_state]
    exact h.resolvent
  · intro f
    let e := Equiv.refl ↥s.active
    obtain ⟨hs,hw⟩ := ward_of_damped s D.r _ D.ht.le hd e
    rw [endpointEnergy_eq_S45 s D.r _ e hs hw]
    change S45.qform ((blockState (snapshot D L) D.r).D D.t) (fun i => f i.val) = 0 ↔
      ∃ c : ℝ, ∀ i ∈ L, f i = c
    rw [snapshot_state]
    erw [ho.2.2.1.1.2.2]
    exact exists_congr fun _ =>
      ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.property⟩

theorem snapshot_inverse {y : Torus d m → ℝ} (ho : D.SurvivorControl A L)
    (hy : neutral L y) :
    D.initialState.X D.t y / (1 + D.t ^ (0.10 * S78.delta)) ≤
      Xof (snapshot D L) D.r D.t y ∧
    Xof (snapshot D L) D.r D.t y ≤
      D.initialState.X D.t y / (1 - D.t ^ (0.10 * S78.delta)) := by
  have hc : Sweep.Comparison (D.initialState.D D.t) (snapshot D L).active
      ((blockState (snapshot D L) D.r).D D.t) (S45.power D.t (S45.delta / 10)) := by
    rw [snapshot_state]
    exact ho.2.2.1
  have he := compare_endpoint (snapshot D L) D.r D.ht.le (snapshot_damped D L) hc y hy
  rw [show (0.10 * S78.delta) = S45.delta / 10 by norm_num [S78.delta,S45.delta]]
  exact he

end Anderson.Scheduling.Recenter
