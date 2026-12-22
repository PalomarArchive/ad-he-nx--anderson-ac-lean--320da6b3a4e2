module

public import General.SweepData
public import AndersonAC.S45.SchurProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Deleting a tagged site is a rank-one change to the full damped
matrix, followed by restriction of its inverse. Both matrices are units
on the common good event, so the scalar denominator is nonzero even
before imposing a quantitative smallness condition. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem den_ne_zero {A : CMat ι} (hA : IsUnit A) (i : ι) (a : ℂ)
    (hu : IsUnit (A + Matrix.diagonal (Pi.single i a))) :
    1 + a * A⁻¹ i i ≠ 0 := by
  intro h
  let B := A + Matrix.diagonal (Pi.single i a)
  have he : A⁻¹ * B = 1 + A⁻¹ * Matrix.diagonal (Pi.single i a) := by
    unfold B
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA)]
  have row (j : ι) : (A⁻¹ * B) i j = 0 := by
    rw [he,Matrix.add_apply,Matrix.mul_diagonal]
    by_cases hj : j = i
    · subst j
      rw [Matrix.one_apply_eq, Pi.single_eq_same,mul_comm]
      exact h
    · simp [Matrix.one_apply,Pi.single_apply,hj,Ne.symm hj]
  have hi : A⁻¹ * B * (B⁻¹ * A) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc B,Matrix.mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp hu),
      Matrix.one_mul, Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA)]
  have hh : (A⁻¹ * B * (B⁻¹ * A)) i i = 1 := by rw [hi,Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hh
  simp [row] at hh

namespace Data
variable (D : Data ι)

theorem erase_eq {A : Finset ι} {x : ι} (hx : x ∈ A) :
    D.full (A.erase x) = D.full A + Matrix.diagonal (Pi.single x (D.cost x)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases h : i = x
    · subst i
      simp [full,matrix,hx]
    · simp [full,matrix,h,Pi.single_apply]
  · simp [full,matrix,Matrix.diagonal_apply,hij]

theorem denominator {A : Finset ι} {x : ι} (hx : x ∈ A) :
    1 + D.cost x * (D.full A)⁻¹ x x ≠ 0 :=
  den_ne_zero (D.unit A) _ _ (by rw [← D.erase_eq hx]; exact D.unit _)

theorem masked (A : Finset ι) :
    (D.live A).g = mask (D.live A).live (D.live A).g := by
  ext i j
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [live,current,mask,pad,restrict,hi,hj]

theorem step {A : Finset ι} {x : ι} (hx : x ∈ A) :
    StepRel D.t D.r (D.live A) (D.live (A.erase x)) x (D.ξ x) := by
  refine ⟨hx,rfl,?_,?_⟩
  · have hu := (AgentS45.physical_rank_one_proof (D.full A) x (D.cost x) (D.unit A)
      (D.denominator hx)).2
    rw [← D.erase_eq hx] at hu
    apply Matrix.ext
    intro i j
    by_cases hi : i ∈ A.erase x
    · by_cases hj : j ∈ A.erase x
      · have hi' := (Finset.mem_erase.mp hi).2
        have hj' := (Finset.mem_erase.mp hj).2
        rw [D.live_entry hi hj,hu]
        change _ = (mask (A.erase x) _) i j
        simp only [mask,pad,hi,hj,dif_pos]
        change _ = (D.live A).g i j - D.cost x * (D.live A).g i x * (D.live A).g x j /
          (1 + D.cost x * (D.live A).g x x)
        rw [D.live_entry hi' hj',D.live_entry hi' hx,D.live_entry hx hj',D.live_entry hx hx]
      · simp [live,current,mask,pad,hi,hj]
    · simp [live,current,mask,pad,hi]
  · rw [D.live_entry hx hx]
    exact D.denominator hx

end Data
end Anderson.Sweep
