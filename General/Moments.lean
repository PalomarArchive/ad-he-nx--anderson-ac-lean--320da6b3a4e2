module

public import General.Law

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Compactly supported moments. Nonsingularity of the degree-two moment
matrix follows from absolute continuity, with no regularity or strict
positivity assumption on the density. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace Law
variable (P : Law)

theorem ae_box : ∀ᵐ x ∂P.μ, x ∈ Icc (-P.R) P.R :=
  P.support.mono fun _ hx => abs_le.mp hx

theorem continuous_bound {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ B : ℝ, ∀ᵐ x ∂P.μ, ‖f x‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := f) (s := Icc (-P.R) P.R) hf.continuousOn
  exact ⟨B, P.ae_box.mono hB⟩

theorem continuous_int {f : ℝ → ℝ} (hf : Continuous f) : Integrable f P.μ := by
  obtain ⟨B,hB⟩ := P.continuous_bound hf
  exact Integrable.of_bound hf.aestronglyMeasurable B hB

theorem raw_second : (∫ x, x^2 ∂P.μ) = P.variance + P.mean ^ 2 := by
  have hi : Integrable (fun x => x ^ 2) P.μ := P.continuous_int (continuous_id.pow 2)
  have he : (fun x => (x - P.mean) ^ 2) =
      fun x => x ^ 2 - (2 * P.mean) * x + P.mean ^ 2 := by funext; ring
  have hsub : Integrable (fun x => x ^ 2 - 2 * P.mean * x) P.μ :=
    hi.sub (P.id_int.const_mul _)
  rw [variance, he, integral_add hsub (integrable_const _),
    integral_sub hi (P.id_int.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  change _ = (∫ x, x ^ 2 ∂P.μ) - 2 * P.mean * P.mean + P.mean ^ 2 + P.mean ^ 2
  ring

theorem ac : P.μ ≪ (volume : Measure ℝ) := by
  intro s hs
  refine le_zero_iff.mp ((P.density s).trans ?_)
  rw [Measure.smul_apply, smul_eq_mul, hs, mul_zero]

end Law

namespace Moments
open Matrix
abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def feature (i : Fin 3) (x : ℝ) : ℝ := x ^ i.val

def quad (c : V) (x : ℝ) : ℝ := ∑ i, c i * feature i x

theorem feature_cont (i : Fin 3) : Continuous (feature i) := continuous_id.pow _

theorem quad_cont (c : V) : Continuous (quad c) := by
  unfold quad feature
  fun_prop

theorem expand (c : V) (x : ℝ) :
    quad c x = c 0 + c 1*x + c 2*x^2 := by
  simp [quad, feature, Fin.sum_univ_succ]
  ring

open Polynomial in
theorem zero_coeff (P : Law) (c : V) (h : ∀ᵐ x ∂P.μ, quad c x = 0) : c = 0 := by
  let p : Polynomial ℝ := C (c 0) + C (c 1) * X + C (c 2) * X^2
  have he (x : ℝ) : p.eval x = quad c x := by simp [p, expand]
  have hp : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    intro hfin
    have hnull := P.ac (hfin.measure_zero volume)
    have hbad : ∀ᵐ x ∂P.μ, x ∉ {x | p.IsRoot x} := by
      simpa only [ae_iff, not_not, setOf_mem_eq] using hnull
    obtain ⟨x,hx,hn⟩ := (h.and hbad).exists
    exact hn ((he x).trans hx)
  have hall (x : ℝ) : c 0 + c 1*x + c 2*x^2 = 0 := by
    rw [← expand, ← he, hp, eval_zero]
  have h0 := hall 0
  have h1 := hall 1
  have hm := hall (-1)
  funext i
  fin_cases i <;> norm_num at * <;> linarith

def gram (μ : Measure ℝ) : Mat :=
  Matrix.of fun i j => ∫ x, feature i x * feature j x ∂μ

def raw (μ : Measure ℝ) : V := fun i => ∫ x, feature i x ∂μ

theorem gram_mul (P : Law) (S : Set ℝ) (i : Fin 3) (c : V) :
    (gram (P.μ.restrict S) *ᵥ c) i = ∫ x in S, feature i x * quad c x ∂P.μ := by
  simp only [gram, mulVec, dotProduct, Matrix.of_apply, quad, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by ring
  · intro j _
    exact (P.continuous_int ((feature_cont i).mul (continuous_const.mul (feature_cont j)))).restrict

theorem gram_square (P : Law) (c : V) :
    c ⬝ᵥ (gram P.μ *ᵥ c) = ∫ x, quad c x ^ 2 ∂P.μ := by
  have hmul (i : Fin 3) : (gram P.μ *ᵥ c) i = ∫ x, feature i x * quad c x ∂P.μ := by
    simpa only [Measure.restrict_univ] using gram_mul P univ i c
  simp only [dotProduct, hmul, ← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    conv_rhs => rw [sq]; lhs; unfold quad
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact P.continuous_int (continuous_const.mul ((feature_cont i).mul (quad_cont c)))

theorem gram_unit (P : Law) : IsUnit (gram P.μ).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  apply sub_eq_zero.mp
  have h : (gram P.μ *ᵥ (x-y)) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
  have hz : (∫ t, quad (x-y) t ^ 2 ∂P.μ) = 0 := by
    rw [← gram_square, h, dotProduct_zero]
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (P.continuous_int ((quad_cont (x-y)).pow 2))).mp hz
  exact zero_coeff P (x-y) (ha.mono fun _ hx => sq_eq_zero_iff.mp hx)

end Moments
end Anderson
