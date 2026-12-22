module

public import General.ConcreteContinuationCore

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial contraction of the two-port state is inherited without
constant loss. The real squared weights form an isometric inclusion.
See also AndersonAC.AgentS78.PadNorm for the inclusion matrix case. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

def frame : Matrix (I × Bool) I ℂ :=
  fun x i => if x.1 = i then (D.weight x.2 : ℂ)^2 else 0

def lifted := (D.live Finset.univ).ambient D.ref

theorem lifted_entry (x y : I × Bool) :
    D.lifted.g x y = (D.weight x.2 : ℂ) * D.weight y.2 * (D.base Finset.univ).g x.1 y.1 := by
  change mask (D.live Finset.univ).live (D.live Finset.univ).g x y = _
  rw [← D.masked]
  exact D.entry (by rw [ports_all]; exact Finset.mem_univ _)
    (by rw [ports_all]; exact Finset.mem_univ _)

theorem frame_mul (M : CMat I) (x y : I × Bool) :
    (D.frame * M * (D.frame)ᴴ) x y =
      (D.weight x.2 : ℂ)^2 * M x.1 y.1 * (D.weight y.2 : ℂ)^2 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single y.1]
  · rw [Matrix.mul_apply,Finset.sum_eq_single x.1]
    · simp [frame,Matrix.conjTranspose_apply,Complex.star_def]
    · intro i _ hi
      simp [frame,Ne.symm hi]
    · simp
  · intro j _ hj
    simp [frame,Matrix.conjTranspose_apply,Ne.symm hj]
  · simp

theorem lifted_kernel :
    D.lifted.K D.t = D.frame * (D.base Finset.univ).K D.t * (D.frame)ᴴ := by
  ext i j
  rw [D.frame_mul]
  simp only [State.K,Blueprint.entrywiseSquare,State.h,Matrix.smul_apply,smul_eq_mul,
    D.lifted_entry]
  ring

namespace Physical
variable {D} {C : ℝ} (h : D.Physical C)
include h

theorem frame_orthonormal : (D.frame)ᴴ * D.frame = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · rw [Fintype.sum_bool]
    have hm (b : Bool) : (D.weight b : ℂ)^2 * (D.weight b : ℂ)^2 = (D.share b : ℂ) := by
      rw [← pow_add,← Complex.ofReal_pow,h.weight_four]
    by_cases hij : i = j
    · subst j
      simp [Matrix.conjTranspose_apply,frame,Complex.star_def,hm,share]
    · simp [Matrix.conjTranspose_apply,frame,hij,Matrix.one_apply]
  · intro k _ hki
    simp [Matrix.conjTranspose_apply,frame,hki]
  · simp

theorem frame_norm : ‖D.frame‖ ≤ 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self D.frame
  rw [h.frame_orthonormal] at he
  have hn : ‖(1 : CMat I)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg D.frame]

theorem contraction : ‖D.lifted.K D.t‖ ≤ ‖(D.base Finset.univ).K D.t‖ := by
  have hn := h.frame_norm
  have ht : ‖(D.frame)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hn
  let K := (D.base Finset.univ).K D.t
  rw [D.lifted_kernel]
  calc
    ‖D.frame * K * (D.frame)ᴴ‖ ≤ ‖D.frame * K‖ * ‖(D.frame)ᴴ‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ (‖D.frame‖ * ‖K‖) * 1 := mul_le_mul (Matrix.l2_opNorm_mul _ _) ht
        (norm_nonneg _) (by positivity)
    _ ≤ ‖K‖ := by rw [mul_one]; exact mul_le_of_le_one_left (norm_nonneg _) hn

end Physical
end Anderson.Sweep.SplitSweep
