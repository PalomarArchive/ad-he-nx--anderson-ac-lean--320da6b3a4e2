module

public import General.ConcreteComparisonVector
public import General.ConcreteComparisonReset
public import General.SweepData
public import AndersonAC.AgentS78.S45Join

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Any physical upper half-plane solution is singled out by its equation. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep Matrix AndersonAC AndersonAC.S45
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
variable {M : CMat I} {r s : I → ℂ} {t K : ℝ}

def Solves (M : CMat I) (t K : ℝ) (r : I → ℂ) : Prop :=
  (∀ i j, M i j = M j i ∧ (M i j).im = 0) ∧
  ∀ i, 1 / K ≤ (r i).im ∧ S78.resetInverse M r t i i = r i

namespace Solves

theorem hermitian (h : Solves M t K r) : M.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [Complex.star_def, Complex.conj_eq_iff_im.mpr (h.1 j i).2, (h.1 j i).1]

theorem symmetric (h : Solves M t K r) : (S78.resetInverse M r t).IsSymm := by
  have hm : M.IsSymm := Matrix.IsSymm.ext (fun i j => (h.1 j i).1)
  have he := hm.sub ((Matrix.isSymm_diagonal r).smul (t : ℂ))
  unfold S78.resetInverse Matrix.IsSymm
  rw [Matrix.transpose_nonsing_inv, he.eq]

theorem unit (ht : 0 < t) (hK : 0 < K) (h : Solves M t K r) :
    IsUnit (M - (t : ℂ) • Matrix.diagonal r).det := by
  exact ((M - (t : ℂ) • Matrix.diagonal r).isUnit_iff_isUnit_det).mp
    (SolS9.damped_isUnit M h.hermitian t (1 / K) ht (one_div_pos.mpr hK) r (fun i => (h.2 i).1))

theorem rows (ht : 0 < t) (hK : 0 < K) (h : Solves M t K r) (i : I) :
    t * ∑ j, (r j).im * ‖S78.resetInverse M r t i j‖ ^ 2 = (r i).im := by
  have hw : (updated M r t).ward t := by
    refine no_reserve_ward M r (fun _ => 0) t ht h.hermitian _ rfl h.symmetric ?_
    have he : Matrix.diagonal (stepValue r (fun _ => 0) t) = (t : ℂ) • Matrix.diagonal r := by
      ext k l
      by_cases he : k = l <;> simp [he, stepValue]
    rw [he]
    exact Matrix.nonsing_inv_mul _ (h.unit ht hK)
  have hr := AgentS78.S45_ward_row _ _ hw i
  simp only [State.q, State.p, State.h, updated, Matrix.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t), mul_pow,
    Real.sq_sqrt ht.le] at hr
  rw [(h.2 i).2] at hr
  rw [hr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem unique (ht : 0 < t) (hK : 0 < K) (h : Solves M t K r) (h' : Solves M t K s) : r = s := by
  have hr := fun i => (h.2 i).2
  have hs := fun i => (h'.2 i).2
  refine VectorPoint.unique ht hr hs (fun i => (one_div_pos.mpr hK).trans_le (h.2 i).1)
    (fun i => (one_div_pos.mpr hK).trans_le (h'.2 i).1) (h.rows ht hK) ?_ ?_
  · intro i
    exact (congrArg (fun z => t * z) (Finset.sum_congr rfl (fun j _ => by
      rw [h'.symmetric.apply i j]))).trans (h'.rows ht hK i)
  · exact VectorPoint.mixed (Matrix.nonsing_inv_mul _ (h.unit ht hK))
      (Matrix.mul_nonsing_inv _ (h'.unit ht hK)) hr hs

end Solves

end Anderson.Scheduling.Recenter
