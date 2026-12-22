module

public import General.ConcreteContinuationCore

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Each unused site contributes both split weights to the Ward identity.
After the ordinary port is consumed the remaining mass is exactly θ. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

theorem live_h (R : Finset I) (x y : (D.live R).live) :
    ((D.live R).state D.ref).h D.t x y =
      (D.weight x.val.2 : ℂ) * D.weight y.val.2 * (D.base R).h D.t x.val.1 y.val.1 := by
  simp only [State.h,Matrix.smul_apply,smul_eq_mul]
  change (Real.sqrt D.t:ℂ) * (D.live R).g x.val y.val = _
  rw [D.entry x.property y.property]
  unfold base
  dsimp only
  ring

theorem live_im (R : Finset I) (x y : (D.live R).live) :
    matrixIm ((D.live R).state D.ref).g x y =
      (D.weight x.val.2 : ℂ) * D.weight y.val.2 * matrixIm (D.base R).g x.val.1 y.val.1 := by
  change (((D.live R).g x.val y.val).im : ℂ) = _
  rw [D.entry x.property y.property,← Complex.ofReal_mul,Complex.im_ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_mul]
  rfl

theorem port_p (R : Finset I) (y : (D.live R).live) :
    (((D.live R).state D.ref).p y : ℂ) =
    (D.weight y.val.2 : ℂ)^2 * ((D.r y.val.1).im : ℂ) := by
  change ((D.ref y.val).im : ℂ) = _
  rw [ref,← Complex.ofReal_pow,Complex.im_ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow]

theorem ward_term (R : Finset I) (x z y : (D.live R).live) :
    let a := (D.live R).state D.ref
    let s := D.base R
    a.h D.t x y * (a.p y : ℂ) * star (a.h D.t z y) =
      (D.weight x.val.2 : ℂ) * D.weight z.val.2 *
      ((D.weight y.val.2 : ℂ)^4 * (s.h D.t x.val.1 y.val.1 *
        ((D.r y.val.1).im : ℂ) * star (s.h D.t z.val.1 y.val.1))) := by
  dsimp only
  rw [D.live_h,D.live_h,D.port_p]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
  ring

namespace Physical
variable {D} {C : ℝ} (h : D.Physical C)
include h

theorem port_sum (R : Finset I) (f : I → ℂ) :
    (∑ y : ports R, (D.weight y.val.2 : ℂ)^4 * f y.val.1) =
    ∑ i, (D.mass R i : ℂ) * f i := by
  rw [Finset.sum_coe_sort (ports R) (fun y => (D.weight y.2 : ℂ)^4 * f y.1)]
  rw [ports, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  by_cases hi : i ∈ R
  · simp only [hi, or_true, ite_true, ← Complex.ofReal_pow, h.weight_four,share,mass,
      Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  · simp [hi, ← Complex.ofReal_pow, h.weight_four,share,mass]

theorem ward (R : Finset I) : ((D.live R).state D.ref).ward D.t := by
  apply Matrix.ext
  intro x z
  let s := D.base R
  let f := fun i => s.h D.t x.val.1 i * ((D.r i).im : ℂ) * star (s.h D.t z.val.1 i)
  have he : matrixIm s.g x.val.1 z.val.1 = ∑ i, (D.mass R i : ℂ) * f i := by
    have hh := h.base_ward R
    change s.h D.t * Matrix.diagonal (fun i => (s.p i : ℂ)) * (s.h D.t)ᴴ = matrixIm s.g at hh
    rw [← hh,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,
      show s.p i = D.mass R i * (D.r i).im by
        change (D.scale R i).im = _
        rw [scale,Complex.im_ofReal_mul],Complex.ofReal_mul]
    unfold f
    ring
  rw [D.live_im,he,← h.port_sum R f,Finset.mul_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  exact D.ward_term R x z y

end Physical
end Anderson.Sweep.SplitSweep
