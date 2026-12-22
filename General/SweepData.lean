module

public import General.SweepWard

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The terminal determinant condition yields the physical inverse and
the Ward identity for every active set on the same outcome. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Data (ι : Type) [Fintype ι] [DecidableEq ι] where
  B : CMat ι
  r : ι → ℂ
  ξ : ι → ℝ
  t : ℝ
  p : ℝ
  ht : 0 < t
  hp : 0 < p
  lower : ∀ i, p ≤ (r i).im
  hermitian : B.IsHermitian
  symmetric : B.IsSymm
  terminals : ∀ A, IsUnit (terminal B A).det

namespace Data
variable (D : Data ι)

def cost := stepValue D.r D.ξ D.t
def full (A : Finset ι) := matrix D.B D.cost A
def live (A : Finset ι) := current D.B D.r D.ξ D.t A

theorem cost_bound (i : ι) : D.t * D.p ≤ (D.cost i).im := by
  rw [cost,change_im]
  exact mul_le_mul_of_nonneg_left (D.lower i) D.ht.le

theorem unit (A : Finset ι) : IsUnit (D.full A) :=
  (inverse D.B D.cost A D.hermitian (D.terminals A) (mul_pos D.ht D.hp)
    (fun i _ => D.cost_bound i)).1

theorem live_entry {A : Finset ι} {i j : ι} (hi : i ∈ A) (hj : j ∈ A) :
    (D.live A).g i j = (D.full A)⁻¹ i j := current_entry hi hj

theorem active_inverse (A : Finset ι) : ((D.live A).state D.r).g =
    (SolS78.activeSchur D.B A - Matrix.diagonal (fun i : A => D.cost i.val))⁻¹ :=
  (current_state _ _ _ _ _).trans
    (inverse D.B D.cost A D.hermitian (D.terminals A) (mul_pos D.ht D.hp)
      (fun i _ => D.cost_bound i)).2

theorem symm (A : Finset ι) : ((D.live A).state D.r).g.IsSymm :=
  current_symm _ _ _ _ _ D.symmetric

theorem ward (A : Finset ι) : ((D.live A).state D.r).ward D.t := by
  have hh := hermitian_schur D.hermitian A
  let S := SolS78.activeSchur D.B A - Matrix.diagonal (fun i : A => D.cost i.val)
  have hS : IsUnit S := by
    simpa [S] using SolS9.damped_isUnit _ hh 1 (D.t * D.p)
      (by norm_num) (mul_pos D.ht D.hp) (fun i : A => D.cost i.val)
      (fun i => D.cost_bound i.val)
  refine no_reserve_ward _ (fun i : A => D.r i.val) (fun i : A => D.ξ i.val)
    D.t D.ht hh _ rfl (D.symm A) ?_
  rw [D.active_inverse]
  exact Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS)

end Data
end Anderson.Sweep
