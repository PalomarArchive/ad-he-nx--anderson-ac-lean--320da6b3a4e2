module

public import General.MonitorPadding

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Portions adapted from Yao Xu, anderson-ac-lean4, Apache 2.0.
   The numerical monitor estimates apply to variable moments and no binary sampler. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem posSemidef_map_ofReal {H : Type*} [Fintype H] [DecidableEq H]
    {M : S45.RMat H} (hM : M.PosSemidef) :
    (M.map (fun a : ℝ => (a : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  obtain ⟨hH, hpos⟩ := hM
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hH i) j
    simpa [Matrix.conjTranspose_apply] using this
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym]
  · set u : H → ℝ := fun i => (x i).re
    set v : H → ℝ := fun i => (x i).im
    have hu := hpos u
    have hv := hpos v
    simp only [star_trivial] at hu hv
    have hre : (star x ⬝ᵥ (M.map (fun a : ℝ => (a : ℂ)) *ᵥ x)).re =
        u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.star_apply, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, u, v]
      ring
    have him : (star x ⬝ᵥ (M.map (fun a : ℝ => (a : ℂ)) *ᵥ x)).im = 0 := by
      have hexp : (star x ⬝ᵥ (M.map (fun a : ℝ => (a : ℂ)) *ᵥ x)).im =
          ∑ i, ∑ j, M i j * ((x i).re * (x j).im - (x i).im * (x j).re) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.im_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hexp]
      have h2 : (∑ i, ∑ j, M i j * ((x i).re * (x j).im - (x i).im * (x j).re)) =
          -∑ i, ∑ j, M i j * ((x i).re * (x j).im - (x i).im * (x j).re) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsym]
        ring
      linarith
    rw [Complex.nonneg_iff]
    exact ⟨by rw [hre]; exact add_nonneg hu hv, him.symm⟩

theorem real_sq_sum_le_complex {H ι : Type*} [Fintype H] [DecidableEq H]
    (s : Finset ι) (X : ι → S45.RMat H) (R : ℝ)
    (h : (∑ i ∈ s, (X i) ^ 2) ≤ R • (1 : S45.RMat H)) :
    (∑ i ∈ s, ((X i).map (fun a : ℝ => (a : ℂ))) ^ 2) ≤ R • (1 : S45.CMat H) := by
  rw [Matrix.le_iff] at h ⊢
  have hpsd := posSemidef_map_ofReal h
  have heq : (R • (1 : S45.RMat H) - ∑ i ∈ s, (X i) ^ 2).map (fun a : ℝ => (a : ℂ)) =
      R • (1 : S45.CMat H) - ∑ i ∈ s, ((X i).map (fun a : ℝ => (a : ℂ))) ^ 2 := by
    ext a b
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.sum_apply, sq, Matrix.mul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    split_ifs <;> simp
  rwa [heq] at hpsd

theorem real_map_complex_norm_le {H : Type*} [Fintype H] [DecidableEq H]
    (A : S45.RMat H) :
    ‖A.map (fun a : ℝ => (a : ℂ))‖ ≤ ‖A‖ := by
  set Y : S45.CMat H := A.map (fun a : ℝ => (a : ℂ)) with hY
  have key : ∀ x : EuclideanSpace ℂ H,
      ‖(EuclideanSpace.equiv H ℂ).symm (Y *ᵥ x)‖ ≤ ‖A‖ * ‖x‖ := by
    intro x
    let u : EuclideanSpace ℝ H := (EuclideanSpace.equiv H ℝ).symm (fun i => (x i).re)
    let v : EuclideanSpace ℝ H := (EuclideanSpace.equiv H ℝ).symm (fun i => (x i).im)
    have hu := Matrix.l2_opNorm_mulVec A u
    have hv := Matrix.l2_opNorm_mulVec A v
    have hcomp : ∀ i, ‖(Y *ᵥ x) i‖ ^ 2 = ((A *ᵥ u) i) ^ 2 + ((A *ᵥ v) i) ^ 2 := by
      intro i
      have hre : ((Y *ᵥ x) i).re = (A *ᵥ u) i := by
        simp [hY, u, v, Matrix.mulVec, dotProduct, Complex.re_sum]
      have him : ((Y *ᵥ x) i).im = (A *ᵥ v) i := by
        simp [hY, u, v, Matrix.mulVec, dotProduct, Complex.im_sum]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      ring
    have hY2 : ‖(EuclideanSpace.equiv H ℂ).symm (Y *ᵥ x)‖ ^ 2 =
        ‖(EuclideanSpace.equiv H ℝ).symm (A *ᵥ u)‖ ^ 2 +
          ‖(EuclideanSpace.equiv H ℝ).symm (A *ᵥ v)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(Y *ᵥ x) i‖ ^ 2 = ‖(A *ᵥ u) i‖ ^ 2 + ‖(A *ᵥ v) i‖ ^ 2
      rw [hcomp i, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hx2 : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖x i‖ ^ 2 = ‖(x i).re‖ ^ 2 + ‖(x i).im‖ ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      ring
    have hA0 := norm_nonneg A
    have hsq : ‖(EuclideanSpace.equiv H ℂ).symm (Y *ᵥ x)‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
      rw [hY2, mul_pow, hx2]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
      rw [mul_pow] at h1 h2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  rw [← Matrix.l2_opNorm_toEuclideanCLM Y]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) key


end AndersonAC.Monitor
