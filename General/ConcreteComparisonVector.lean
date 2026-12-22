module

public import AndersonAC.MathImports

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Uniqueness for the vector-valued diagonal equation. At a maximizer of the
difference divided by the geometric mean of the imaginary parts, the Ward
normalizations would force equality in the triangle inequality. The
positive imaginary parts make the diagonal term strictly smaller.
-/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Matrix
open scoped Matrix ComplexConjugate

namespace VectorPoint
variable {I : Type} [Fintype I] [DecidableEq I]
variable {A G J : Matrix I I ℂ} {r s : I → ℂ} {t : ℝ}

def denom (r s : I → ℂ) (i : I) := Real.sqrt (r i).im * Real.sqrt (s i).im

private theorem product_strict {a b z : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (hz : 0 < ‖z‖) :
    (conj z * (a * z * b)).re < ‖z‖ ^ 2 * (‖a‖ * ‖b‖) := by
  have hh : (a * b).re < ‖a‖ * ‖b‖ := by
    rw [Complex.mul_re]
    refine (sub_lt_self _ (mul_pos ha hb)).trans_le ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
      (abs_nonneg _) (norm_nonneg _)
  rw [show conj z * (a * z * b) = (z * conj z) * (a * b) by ring, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_lt_mul_of_pos_left hh (sq_pos_of_pos hz)

omit [DecidableEq I] in
private theorem ward_product (_ht : 0 < t) (i : I)
    (hrow : t * ∑ j, (r j).im * ‖G i j‖ ^ 2 = (r i).im)
    (hcol : t * ∑ j, (s j).im * ‖J j i‖ ^ 2 = (s i).im)
    (hp : ∀ j, 0 < (r j).im) (hq : ∀ j, 0 < (s j).im) :
    t * (∑ j, denom r s j * (‖G i j‖ * ‖J j i‖)) ≤ denom r s i := by
  let X j := Real.sqrt (r j).im * ‖G i j‖
  let Y j := Real.sqrt (s j).im * ‖J j i‖
  have hx : t * (∑ j, X j ^ 2) = (r i).im := by
    simpa only [X, mul_pow, Real.sq_sqrt (hp _).le] using hrow
  have hy : t * (∑ j, Y j ^ 2) = (s i).im := by
    simpa only [Y, mul_pow, Real.sq_sqrt (hq _).le] using hcol
  have he (j : I) : denom r s j * (‖G i j‖ * ‖J j i‖) = X j * Y j := by
    unfold denom X Y
    ring
  simp_rw [he]
  have hsum : (t * (∑ j, X j * Y j)) ^ 2 ≤ denom r s i ^ 2 := by
    calc
      _ = t ^ 2 * (∑ j, X j * Y j)^2 := mul_pow _ _ _
      _ ≤ t ^ 2 * ((∑ j, X j ^ 2) * (∑ j, Y j ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ X Y) (sq_nonneg _)
      _ = (t * (∑ j, X j ^ 2)) * (t * (∑ j, Y j ^ 2)) := by ring
      _ = _ := by
        rw [hx, hy, denom, mul_pow, Real.sq_sqrt (hp i).le, Real.sq_sqrt (hq i).le]
  exact le_of_sq_le_sq hsum (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

omit [DecidableEq I] in
theorem unique (ht : 0 < t)
    (hr : ∀ i, G i i = r i) (hs : ∀ i, J i i = s i)
    (hp : ∀ i, 0 < (r i).im) (hq : ∀ i, 0 < (s i).im)
    (hrow : ∀ i, t * ∑ j, (r j).im * ‖G i j‖ ^ 2 = (r i).im)
    (hcol : ∀ i, t * ∑ j, (s j).im * ‖J j i‖ ^ 2 = (s i).im)
    (hmixed : ∀ i, (r - s) i = (t : ℂ) * ∑ j, G i j * (r - s) j * J j i) :
    r = s := by
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, r k ≠ s k := not_forall.mp (mt funext hne)
  let y := r - s
  have hk' : 0 < ‖y k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
  let D j := denom r s j
  have hd (j : I) : 0 < D j := mul_pos (Real.sqrt_pos.mpr (hp j)) (Real.sqrt_pos.mpr (hq j))
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖y j‖ / D j)
    ⟨k, Finset.mem_univ _⟩
  let a := ‖y i‖ / D i
  have ha : 0 < a := (div_pos hk' (hd k)).trans_le (hmax _ (Finset.mem_univ k))
  have hi : a * D i = ‖y i‖ := div_mul_cancel₀ _ (hd i).ne'
  have hy : 0 < ‖y i‖ := hi ▸ mul_pos ha (hd i)
  have he (j : I) : ‖y j‖ ≤ a * D j := (div_le_iff₀ (hd j)).mp (hmax j (Finset.mem_univ _))
  let Z (j : I) := G i j * y j * J j i
  let V (j : I) := D j * (‖G i j‖ * ‖J j i‖)
  have hb (j : I) : (conj (y i) * Z j).re ≤ ‖y i‖ * a * V j := by
    refine (Complex.re_le_norm _).trans ?_
    unfold Z V
    simp only [norm_mul, Complex.norm_conj]
    calc
      _ ≤ ‖y i‖ * (‖G i j‖ * (a * D j) * ‖J j i‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he j) (norm_nonneg _))
            (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hl : (conj (y i) * Z i).re < ‖y i‖ * a * V i := by
    unfold Z V
    rw [hr i, hs i]
    exact (product_strict (hp i) (hq i) hy).trans_eq (by rw [← mul_assoc (‖y i‖ * a), mul_assoc ‖y i‖ a, hi, sq])
  have hsum := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hb j)
    ⟨i, Finset.mem_univ _, hl⟩
  have heq : ‖y i‖ ^ 2 = t * ∑ j, (conj (y i) * Z j).re := by
    have hz : y i = (t : ℂ) * ∑ j, Z j := hmixed i
    have hz' : y i * conj (y i) = (t : ℂ) * ∑ j, conj (y i) * Z j := by
      conv_lhs => lhs; rw [hz]
      rw [← Finset.mul_sum]
      ring
    rw [Complex.mul_conj', ← Complex.ofReal_pow] at hz'
    simpa only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] using
      congrArg Complex.re hz'
  rw [← Finset.mul_sum] at hsum
  have hw : t * (∑ j, V j) ≤ D i := ward_product ht i (hrow i) (hcol i) hp hq
  have hbad : ‖y i‖ ^ 2 < ‖y i‖ ^ 2 := by
    calc
      _ = _ := heq
      _ < t * (‖y i‖ * a * ∑ j, V j) := mul_lt_mul_of_pos_left hsum ht
      _ = ‖y i‖ * a * (t * ∑ j, V j) := by ring
      _ ≤ ‖y i‖ * a * D i := mul_le_mul_of_nonneg_left hw (mul_pos hy ha).le
      _ = _ := by rw [mul_assoc, hi, sq]
  exact lt_irrefl _ hbad

theorem mixed (hG : G * (A - (t : ℂ) • diagonal r) = 1)
    (hJ : (A - (t : ℂ) • diagonal s) * J = 1)
    (hr : ∀ i, G i i = r i) (hs : ∀ i, J i i = s i) (i : I) :
    (r - s) i = (t : ℂ) * ∑ j, G i j * (r - s) j * J j i := by
  have he : G - J = (t : ℂ) • (G * diagonal (r - s) * J) := by
    calc
      _ = G * ((A - (t : ℂ) • diagonal s) - (A - (t : ℂ) • diagonal r)) * J := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hJ, Matrix.mul_one, hG, Matrix.one_mul]
      _ = _ := by
        rw [show A - (t : ℂ) • diagonal s - (A - (t : ℂ) • diagonal r) =
          (t : ℂ) • diagonal (r - s) by
            rw [show r - s = fun i => r i - s i from rfl, ← Matrix.diagonal_sub, smul_sub]
            abel,
          Matrix.mul_smul, Matrix.smul_mul]
  have h := congrFun (congrFun he i) i
  rw [Matrix.sub_apply, hr, hs, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
  simp_rw [Matrix.mul_diagonal] at h
  exact h

end VectorPoint
end Anderson.Scheduling.Recenter

