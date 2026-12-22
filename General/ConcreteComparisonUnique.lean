module

public import AndersonAC.MathImports

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The scalar diagonal equation has at most one upper half-plane solution at
each prescribed site. No norm estimate, small scale, or a priori rectangle
for the solution is required. The same resolvent identity gives the mixed
product and the two Ward normalizations.
-/
noncomputable section
namespace Anderson.Scheduling
open Matrix
open scoped Matrix ComplexConjugate

namespace ScalarPoint
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A G J : Matrix ι ι ℂ} {r s : ℂ} {t : ℝ} {i : ι}

def shift (A : Matrix ι ι ℂ) (t : ℝ) (r : ℂ) :=
  A - ((t : ℂ) * r) • (1 : Matrix ι ι ℂ)

omit [Fintype ι] in
theorem shift_adjoint (hA : A.IsHermitian) (t : ℝ) (r : ℂ) :
    (shift A t r)ᴴ = shift A t (conj r) := by
  simp only [shift, Matrix.conjTranspose_sub, hA.eq, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, map_mul, Complex.conj_ofReal]

theorem mixed (hG : G * shift A t r = 1) (hJ : shift A t s * J = 1)
    (hr : G i i = r) (hs : J i i = s) (hne : r ≠ s) :
    (t : ℂ) * (∑ j, G i j * J j i) = 1 := by
  have hd : shift A t s - shift A t r = ((t : ℂ) * (r - s)) • (1 : Matrix ι ι ℂ) := by
    rw [shift, shift, mul_sub, sub_smul]
    abel
  have H : G - J = ((t : ℂ) * (r - s)) • (G * J) := by
    calc
      _ = G * (shift A t s - shift A t r) * J := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hJ, Matrix.mul_one,
          hG, Matrix.one_mul]
      _ = _ := by rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h := congrFun (congrFun H i) i
  rw [Matrix.sub_apply, hr, hs, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_one, ← mul_assoc, mul_comm (r - s)]
  exact h.symm

private theorem ne_conj (hr : 0 < r.im) : r ≠ conj r := by
  intro h
  have e := congrArg Complex.im h
  rw [Complex.conj_im] at e
  linarith

theorem row (hA : A.IsHermitian) (hG : G * shift A t r = 1)
    (hr : G i i = r) (hp : 0 < r.im) :
    t * (∑ j, ‖G i j‖ ^ 2) = 1 := by
  have hJ : shift A t (conj r) * Gᴴ = 1 := by
    rw [← shift_adjoint hA, ← Matrix.conjTranspose_mul, hG, Matrix.conjTranspose_one]
  have hh := mixed hG hJ hr (by rw [Matrix.conjTranspose_apply, hr]; rfl) (ne_conj hp)
  apply Complex.ofReal_injective
  push_cast
  refine Eq.trans ?_ hh
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']

theorem col (hA : A.IsHermitian) (hJ : shift A t s * J = 1)
    (hs : J i i = s) (hp : 0 < s.im) :
    t * (∑ j, ‖J j i‖ ^ 2) = 1 := by
  have hG : Jᴴ * shift A t (conj s) = 1 := by
    rw [← shift_adjoint hA, ← Matrix.conjTranspose_mul, hJ, Matrix.conjTranspose_one]
  have hh := mixed hG hJ (i := i) (by rw [Matrix.conjTranspose_apply, hs]; rfl) hs
    (ne_conj hp).symm
  apply Complex.ofReal_injective
  push_cast
  refine Eq.trans ?_ hh
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm (conj _), Complex.mul_conj']

private theorem cross_bound (z w : ℂ) :
    0 ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * w).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im + w.im)]

private theorem cross_strict (hr : 0 < r.im) (hs : 0 < s.im) :
    0 < ‖r‖ ^ 2 + ‖s‖ ^ 2 - 2 * (r * s).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  nlinarith [sq_nonneg (r.re - s.re), sq_pos_of_pos (add_pos hr hs)]

/-- The diagonal fixed point in the upper half-plane is unique. The row
and column identities force equality in the elementary quadratic bound
on every summand, contradicted by the strictly positive diagonal term. -/
theorem unique (hA : A.IsHermitian) (ht : 0 < t)
    (hG : G * shift A t r = 1) (hJ : shift A t s * J = 1)
    (hr : G i i = r) (hs : J i i = s) (hp : 0 < r.im) (hq : 0 < s.im) :
    r = s := by
  by_contra hne
  have hm := congrArg Complex.re (mixed hG hJ hr hs hne)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum, Complex.one_re] at hm
  have hsum : 0 < ∑ j, (‖G i j‖ ^ 2 + ‖J j i‖ ^ 2 - 2 * (G i j * J j i).re) :=
    Finset.sum_pos' (fun j _ => cross_bound _ _) ⟨i, Finset.mem_univ _,
      by rw [hr, hs]; exact cross_strict hp hq⟩
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h := mul_pos ht hsum
  simp only [Complex.mul_re] at h
  linarith only [h, hm, row hA hG hr hp, col hA hJ hs hq]

end ScalarPoint
end Anderson.Scheduling

