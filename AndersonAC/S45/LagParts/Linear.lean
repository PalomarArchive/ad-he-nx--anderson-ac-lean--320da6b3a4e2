module

-- Adapted from LagSupport by Yao Xu (Apache 2.0), with the estimates separated.
public import AndersonAC.S45.LagParts.Rows

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
set_option maxHeartbeats 5000000
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

namespace AndersonAC.AgentS45.LagSupport

open AndersonAC.S45

lemma lagJLinear_const_array_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (h : AndersonAC.S45.CMat P) (c : P → ℂ) (u : P → ℂ)
    (R H T D U A : ℝ)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hfour : ∀ i, ∑ j, ‖h i j‖ ^ 4 ≤ H)
    (hTstar : ∀ i, ‖diagonal (fun j => h i j) * h‖ ^ 2 ≤ T)
    (hdiag : ∀ i, ‖h i i‖ ≤ D)
    (hu : ∀ j, ‖u j‖ ≤ U) (hcoef : ∀ x, ‖c x‖ ≤ A) :
    ∀ i, ∑ x ∈ S, ‖lagJLinear h c (fun j _ => u j) i x‖ ^ 2 ≤
      2 * A ^ 2 * (T * R * U ^ 2 + D ^ 2 * U ^ 2 * H) := by
  intro i
  let full : P → ℂ := fun x =>
    ((diagonal (fun j => h i j) * h) *ᵥ (diagonal (fun j => h i j) *ᵥ u)) x
  let rem : P → ℂ := fun x => h i x ^ 2 * h x x * u x
  have hfull : ∑ x, ‖full x‖ ^ 2 ≤ T * R * U ^ 2 := by
    simpa [full] using diagonal_h_u_energy_le h u R T U hR hT hU hrow hTstar hu i
  have hfullS : ∑ x ∈ S, ‖full x‖ ^ 2 ≤ T * R * U ^ 2 :=
    (sum_subset_univ_le S (fun x => ‖full x‖ ^ 2) (fun x => sq_nonneg _)).trans hfull
  have hremPoint : ∀ x, ‖rem x‖ ^ 2 ≤ D ^ 2 * U ^ 2 * ‖h i x‖ ^ 4 := by
    intro x
    have hdiag2 : ‖h x x‖ ^ 2 ≤ D ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hD).mpr (hdiag x)
    have hu2 : ‖u x‖ ^ 2 ≤ U ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hU).mpr (hu x)
    have hval : ‖rem x‖ ^ 2 = ‖h i x‖ ^ 4 * ‖h x x‖ ^ 2 * ‖u x‖ ^ 2 := by
      change ‖h i x ^ 2 * h x x * u x‖ ^ 2 = _
      rw [norm_mul, norm_mul, norm_pow]
      ring
    rw [hval]
    calc
      ‖h i x‖ ^ 4 * ‖h x x‖ ^ 2 * ‖u x‖ ^ 2 ≤
          ‖h i x‖ ^ 4 * D ^ 2 * U ^ 2 := by
            gcongr
      _ = D ^ 2 * U ^ 2 * ‖h i x‖ ^ 4 := by ring
  have hrem : ∑ x ∈ S, ‖rem x‖ ^ 2 ≤ D ^ 2 * U ^ 2 * H := by
    calc
      ∑ x ∈ S, ‖rem x‖ ^ 2 ≤ ∑ x ∈ S, D ^ 2 * U ^ 2 * ‖h i x‖ ^ 4 :=
        Finset.sum_le_sum fun x hx => hremPoint x
      _ = D ^ 2 * U ^ 2 * ∑ x ∈ S, ‖h i x‖ ^ 4 := by rw [← Finset.mul_sum]
      _ ≤ D ^ 2 * U ^ 2 * H := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        exact (sum_subset_univ_le S (fun x => ‖h i x‖ ^ 4)
          (fun x => pow_nonneg (norm_nonneg _) _)).trans (hfour i)
  have hpoint : ∀ x, ‖lagJLinear h c (fun j _ => u j) i x‖ ^ 2 ≤
      2 * A ^ 2 * (‖full x‖ ^ 2 + ‖rem x‖ ^ 2) := by
    intro x
    have hnorm : ‖lagJLinear h c (fun j _ => u j) i x‖ ≤
        A * (‖full x‖ + ‖rem x‖) := by
      rw [lagJLinear_const_decomp]
      by_cases hix : i = x
      · simp [hix]
        positivity
      · simp only [hix, if_false]
        calc
          ‖c x * (full x - rem x)‖ = ‖c x‖ * ‖full x - rem x‖ := by rw [norm_mul]
          _ ≤ ‖c x‖ * (‖full x‖ + ‖rem x‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
          _ ≤ A * (‖((diagonal (fun j => h i j) * h) *ᵥ
                (diagonal (fun j => h i j) *ᵥ u)) x‖ + ‖h i x ^ 2 * h x x * u x‖) :=
            mul_le_mul_of_nonneg_right (hcoef x)
              (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hnonneg : 0 ≤ ‖full x‖ + ‖rem x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA hnonneg)).mpr hnorm
    nlinarith [sq_nonneg (‖full x‖ - ‖rem x‖)]
  calc
    ∑ x ∈ S, ‖lagJLinear h c (fun j _ => u j) i x‖ ^ 2 ≤
        ∑ x ∈ S, 2 * A ^ 2 * (‖full x‖ ^ 2 + ‖rem x‖ ^ 2) :=
      Finset.sum_le_sum fun x hx => hpoint x
    _ = 2 * A ^ 2 *
        (∑ x ∈ S, ‖full x‖ ^ 2 + ∑ x ∈ S, ‖rem x‖ ^ 2) := by
      calc
        ∑ x ∈ S, 2 * A ^ 2 * (‖full x‖ ^ 2 + ‖rem x‖ ^ 2) =
            ∑ x ∈ S, (2 * A ^ 2 * ‖full x‖ ^ 2 + 2 * A ^ 2 * ‖rem x‖ ^ 2) := by
              apply Finset.sum_congr rfl
              intro x hx
              ring
        _ = (∑ x ∈ S, 2 * A ^ 2 * ‖full x‖ ^ 2) +
            (∑ x ∈ S, 2 * A ^ 2 * ‖rem x‖ ^ 2) := Finset.sum_add_distrib
        _ = (2 * A ^ 2 * ∑ x ∈ S, ‖full x‖ ^ 2) +
            (2 * A ^ 2 * ∑ x ∈ S, ‖rem x‖ ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = _ := by ring
    _ ≤ 2 * A ^ 2 * (T * R * U ^ 2 + D ^ 2 * U ^ 2 * H) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hfullS hrem) (by positivity)

lemma lagJQuadratic_const_array_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (h : AndersonAC.S45.CMat P) (d : P → ℂ) (u : P → ℂ)
    (R H U B : ℝ)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hfour : ∀ i, ∑ j, ‖h i j‖ ^ 4 ≤ H)
    (hu : ∀ j, ‖u j‖ ≤ U) (hcoef : ∀ x, ‖d x‖ ≤ B) :
    ∀ i, ∑ x ∈ S, ‖lagJQuadratic h d (fun j _ => u j) i x‖ ^ 2 ≤
      B ^ 2 * R ^ 2 * U ^ 2 * H := by
  intro i
  have hinner : ∀ x, ‖∑ j, if j = x then 0 else h x j ^ 2 * u j‖ ≤ R * U := by
    intro x
    calc
      ‖∑ j, if j = x then 0 else h x j ^ 2 * u j‖ ≤
          ∑ j, ‖if j = x then 0 else h x j ^ 2 * u j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖h x j‖ ^ 2 * U := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases hjx : j = x
        · simp [hjx]
          positivity
        · calc
            ‖if j = x then (0 : ℂ) else h x j ^ 2 * u j‖ =
                ‖h x j‖ ^ 2 * ‖u j‖ := by simp [hjx, norm_mul, norm_pow]
            _ ≤ ‖h x j‖ ^ 2 * U :=
              mul_le_mul_of_nonneg_left (hu j) (sq_nonneg _)
      _ = (∑ j, ‖h x j‖ ^ 2) * U := by rw [Finset.sum_mul]
      _ ≤ R * U := mul_le_mul_of_nonneg_right (hrow x) hU
  have hpoint : ∀ x ∈ S, ‖lagJQuadratic h d (fun j _ => u j) i x‖ ^ 2 ≤
      B ^ 2 * R ^ 2 * U ^ 2 * ‖h i x‖ ^ 4 := by
    intro x hx
    by_cases hix : i = x
    · simp [lagJQuadratic, hix]
      positivity
    · have hcoef2 : ‖d x‖ ^ 2 ≤ B ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hB).mpr (hcoef x)
      have hinner2 : ‖∑ j, if j = x then 0 else h x j ^ 2 * u j‖ ^ 2 ≤
          R ^ 2 * U ^ 2 := by
        have hn := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR hU)).mpr (hinner x)
        simpa [mul_pow] using hn
      have hval : ‖d x * h i x ^ 2 *
          ∑ j, if j = x then 0 else h x j ^ 2 * u j‖ ^ 2 ≤
          B ^ 2 * R ^ 2 * U ^ 2 * ‖h i x‖ ^ 4 := by
        calc
          _ = ‖d x‖ ^ 2 * ‖h i x‖ ^ 4 *
              ‖∑ j, if j = x then 0 else h x j ^ 2 * u j‖ ^ 2 := by
                rw [norm_mul, norm_mul, norm_pow]
                ring
          _ ≤ B ^ 2 * R ^ 2 * U ^ 2 * ‖h i x‖ ^ 4 := by
                calc
                  ‖d x‖ ^ 2 * ‖h i x‖ ^ 4 *
                      ‖∑ j, if j = x then 0 else h x j ^ 2 * u j‖ ^ 2 =
                    ‖d x‖ ^ 2 * (‖h i x‖ ^ 4 *
                      ‖∑ j, if j = x then 0 else h x j ^ 2 * u j‖ ^ 2) := by ring
                  _ ≤ B ^ 2 * (‖h i x‖ ^ 4 *
                      ‖∑ j, if j = x then 0 else h x j ^ 2 * u j‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right hcoef2
                      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))
                  _ ≤ B ^ 2 * (‖h i x‖ ^ 4 * (R ^ 2 * U ^ 2)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hinner2 (pow_nonneg (norm_nonneg _) _))
                      (sq_nonneg _)
                  _ = B ^ 2 * R ^ 2 * U ^ 2 * ‖h i x‖ ^ 4 := by ring
      simpa [lagJQuadratic, hix] using hval
  have hcoefNonneg : 0 ≤ B ^ 2 * R ^ 2 * U ^ 2 := by positivity
  calc
    ∑ x ∈ S, ‖lagJQuadratic h d (fun j _ => u j) i x‖ ^ 2 ≤
        ∑ x ∈ S, B ^ 2 * R ^ 2 * U ^ 2 * ‖h i x‖ ^ 4 :=
      Finset.sum_le_sum fun x hx => hpoint x hx
    _ = B ^ 2 * R ^ 2 * U ^ 2 * ∑ x ∈ S, ‖h i x‖ ^ 4 := by rw [← Finset.mul_sum]
    _ ≤ B ^ 2 * R ^ 2 * U ^ 2 * H :=
      mul_le_mul_of_nonneg_left
        (sum_subset_univ_le S (fun x => ‖h i x‖ ^ 4)
          (fun x => pow_nonneg (norm_nonneg _) _)
          |>.trans (hfour i)) hcoefNonneg

lemma lagJApply_const_array_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (h : AndersonAC.S45.CMat P) (c d : P → ℂ) (u : P → ℂ)
    (R H T D U A B : ℝ)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hfour : ∀ i, ∑ j, ‖h i j‖ ^ 4 ≤ H)
    (hTstar : ∀ i, ‖diagonal (fun j => h i j) * h‖ ^ 2 ≤ T)
    (hdiag : ∀ i, ‖h i i‖ ≤ D) (hu : ∀ j, ‖u j‖ ≤ U)
    (hcoef : ∀ x, ‖c x‖ ≤ A) (hcoef' : ∀ x, ‖d x‖ ≤ B) :
    ∀ i, ∑ x ∈ S, ‖lagJApply h c d (fun j _ => u j) i x‖ ^ 2 ≤
      4 * A ^ 2 * (T * R * U ^ 2 + D ^ 2 * U ^ 2 * H) +
        2 * B ^ 2 * R ^ 2 * U ^ 2 * H := by
  intro i
  have hlin := lagJLinear_const_array_sq_le S h c u R H T D U A
    hR hH hT hD hU hA hrow hfour hTstar hdiag hu hcoef i
  have hquad := lagJQuadratic_const_array_sq_le S h d u R H U B
    hR hH hU hB hrow hfour hu hcoef' i
  calc
    ∑ x ∈ S, ‖lagJApply h c d (fun j _ => u j) i x‖ ^ 2 ≤
        2 * ∑ x ∈ S, ‖lagJLinear h c (fun j _ => u j) i x‖ ^ 2 +
          2 * ∑ x ∈ S, ‖lagJQuadratic h d (fun j _ => u j) i x‖ ^ 2 := by
      simpa [lagJApply] using (sum_norm_add_sq_le S
        (lagJLinear h c (fun j _ => u j) i)
        (lagJQuadratic h d (fun j _ => u j) i))
    _ ≤ 2 * (2 * A ^ 2 * (T * R * U ^ 2 + D ^ 2 * U ^ 2 * H)) +
        2 * (B ^ 2 * R ^ 2 * U ^ 2 * H) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hlin (by positivity))
        (mul_le_mul_of_nonneg_left hquad (by positivity))
    _ = 4 * A ^ 2 * (T * R * U ^ 2 + D ^ 2 * U ^ 2 * H) +
        2 * B ^ 2 * R ^ 2 * U ^ 2 * H := by ring

lemma lagDirect_array_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (h : AndersonAC.S45.CMat P) (α : P → ℂ)
    (H A t : ℝ) (ht : 0 < t) (hA : 0 ≤ A)
    (hfour : ∀ i, ∑ j, ‖h i j‖ ^ 4 ≤ H)
    (hα : ∀ x, ‖α x‖ ≤ A / Real.sqrt t) :
    ∀ i, ∑ x ∈ S, ‖if i = x then 0 else α x * h i x ^ 2‖ ^ 2 ≤ A ^ 2 / t * H := by
  intro i
  have hpoint : ∀ x ∈ S, ‖if i = x then (0 : ℂ) else α x * h i x ^ 2‖ ^ 2 ≤
      A ^ 2 / t * ‖h i x‖ ^ 4 := by
    intro x hx
    by_cases hix : i = x
    · simp [hix]
      positivity
    · have hα2 : ‖α x‖ ^ 2 ≤ (A / Real.sqrt t) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (div_nonneg hA (Real.sqrt_nonneg _))).mpr (hα x)
      calc
        ‖if i = x then (0 : ℂ) else α x * h i x ^ 2‖ ^ 2 =
            ‖α x‖ ^ 2 * ‖h i x‖ ^ 4 := by
              rw [if_neg hix, norm_mul, norm_pow]
              ring
        _ ≤ (A / Real.sqrt t) ^ 2 * ‖h i x‖ ^ 4 :=
          mul_le_mul_of_nonneg_right hα2 (pow_nonneg (norm_nonneg _) _)
        _ = A ^ 2 / t * ‖h i x‖ ^ 4 := by
          rw [div_pow, Real.sq_sqrt ht.le]
  calc
    ∑ x ∈ S, ‖if i = x then 0 else α x * h i x ^ 2‖ ^ 2 ≤
        ∑ x ∈ S, A ^ 2 / t * ‖h i x‖ ^ 4 :=
      Finset.sum_le_sum fun x hx => hpoint x hx
    _ = A ^ 2 / t * ∑ x ∈ S, ‖h i x‖ ^ 4 := by rw [← Finset.mul_sum]
    _ ≤ A ^ 2 / t * H :=
      mul_le_mul_of_nonneg_left
        (sum_subset_univ_le S (fun x => ‖h i x‖ ^ 4)
          (fun x => pow_nonneg (norm_nonneg _) _)
          |>.trans (hfour i)) (div_nonneg (sq_nonneg A) ht.le)

def lagDirectScaled {P : Type*} [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (z : P → ℝ) (i x : P) : ℂ :=
  if i = x then 0 else
    -((AndersonAC.S45.gamma t s x (z x) +
      s.z t x * (1 - s.K t x x)⁻¹) / (Real.sqrt t : ℂ)) * s.K t i x

def lagForcingScaled {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (z : P → ℝ) (i x : P) : ℂ :=
  lagDirectScaled t s z i x +
    lagJApply (s.h t)
      (fun x => -2 * AndersonAC.S45.gamma t s x (z x))
      (fun x => (AndersonAC.S45.gamma t s x (z x)) ^ 2 -
        (1 - s.K t x x)⁻¹)
      (fun j _ => s.lag t j) i x

lemma lagForcingScaled_array_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (t : ℝ) (s : AndersonAC.S45.State P) (z : P → ℝ)
    (R H T D U G I Z : ℝ)
    (ht : 0 < t) (htle : t ≤ 1)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hU : 0 ≤ U) (hG : 0 ≤ G) (hI : 0 ≤ I) (hZ : 0 ≤ Z)
    (hrow : ∀ i, ∑ j, ‖s.h t i j‖ ^ 2 ≤ R)
    (hfour : ∀ i, ∑ j, ‖s.h t i j‖ ^ 4 ≤ H)
    (hTstar : ∀ i, ‖diagonal (s.h t i) * s.h t‖ ^ 2 ≤ T)
    (hdiag : ∀ i, ‖s.h t i i‖ ≤ D)
    (hlag : ∀ i, ‖s.lag t i‖ ≤ U)
    (hgamma : ∀ x, ‖AndersonAC.S45.gamma t s x (z x)‖ ≤ G)
    (hinv : ∀ x, ‖(1 - s.K t x x)⁻¹‖ ≤ I)
    (hz : ∀ x, ‖s.z t x‖ ≤ Z * Real.sqrt t) :
    ∀ i, ∑ x ∈ S, ‖lagForcingScaled t s z i x‖ ^ 2 ≤
      2 * ((G + Z * I) ^ 2 / t * H) +
        2 * (4 * (2 * G) ^ 2 * (T * R * U ^ 2 + D ^ 2 * U ^ 2 * H) +
          2 * (G ^ 2 + I) ^ 2 * R ^ 2 * U ^ 2 * H) := by
  intro i
  let α : P → ℂ := fun x => -((AndersonAC.S45.gamma t s x (z x) +
    s.z t x * (1 - s.K t x x)⁻¹) / (Real.sqrt t : ℂ))
  let c : P → ℂ := fun x => -2 * AndersonAC.S45.gamma t s x (z x)
  let d : P → ℂ := fun x => (AndersonAC.S45.gamma t s x (z x)) ^ 2 -
    (1 - s.K t x x)⁻¹
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsqrt_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 htle
  have hA_nonneg : 0 ≤ G + Z * I := add_nonneg hG (mul_nonneg hZ hI)
  have hα : ∀ x, ‖α x‖ ≤ (G + Z * I) / Real.sqrt t := by
    intro x
    have hza : ‖s.z t x * (1 - s.K t x x)⁻¹‖ ≤ Z * I * Real.sqrt t := by
      calc
        _ = ‖s.z t x‖ * ‖(1 - s.K t x x)⁻¹‖ := norm_mul _ _
        _ ≤ (Z * Real.sqrt t) * I :=
          mul_le_mul (hz x) (hinv x) (norm_nonneg _) (mul_nonneg hZ (Real.sqrt_nonneg _))
        _ = Z * I * Real.sqrt t := by ring
    have hnum : ‖AndersonAC.S45.gamma t s x (z x) +
        s.z t x * (1 - s.K t x x)⁻¹‖ ≤ G + Z * I := by
      calc
        _ ≤ ‖AndersonAC.S45.gamma t s x (z x)‖ +
            ‖s.z t x * (1 - s.K t x x)⁻¹‖ := norm_add_le _ _
        _ ≤ G + Z * I * Real.sqrt t := add_le_add (hgamma x) hza
        _ ≤ G + Z * I := by
          have hmul := mul_le_mul_of_nonneg_right hsqrt_le (mul_nonneg hZ hI)
          nlinarith [hmul]
    change ‖-((AndersonAC.S45.gamma t s x (z x) +
      s.z t x * (1 - s.K t x x)⁻¹) / (Real.sqrt t : ℂ))‖ ≤ _
    rw [norm_neg, norm_div]
    have hdenom : ‖(Real.sqrt t : ℂ)‖ = Real.sqrt t := by
      simp [Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hdenom]
    exact div_le_div_of_nonneg_right hnum hsqrt.le
  have hcoeff : ∀ x, ‖c x‖ ≤ 2 * G := by
    intro x
    dsimp [c]
    simpa using (mul_le_mul_of_nonneg_left (hgamma x) (by norm_num : 0 ≤ (2 : ℝ)))
  have hcoeff' : ∀ x, ‖d x‖ ≤ G ^ 2 + I := by
    intro x
    dsimp [d]
    calc
      _ ≤ ‖AndersonAC.S45.gamma t s x (z x) ^ 2‖ +
          ‖(1 - s.K t x x)⁻¹‖ := norm_sub_le _ _
      _ = ‖AndersonAC.S45.gamma t s x (z x)‖ ^ 2 +
          ‖(1 - s.K t x x)⁻¹‖ := by rw [norm_pow]
      _ ≤ G ^ 2 + I := add_le_add (sq_le_sq₀ (norm_nonneg _) hG |>.mpr (hgamma x)) (hinv x)
  have hdirect : ∀ i, ∑ x ∈ S, ‖lagDirectScaled t s z i x‖ ^ 2 ≤
      (G + Z * I) ^ 2 / t * H := by
    have hK (i j : P) : s.K t i j = (s.h t i j) ^ 2 := rfl
    intro i
    simpa [lagDirectScaled, α, hK, mul_comm, mul_left_comm, mul_assoc] using
      (lagDirect_array_sq_le S (s.h t) α H (G + Z * I) t ht hA_nonneg hfour hα i)
  have hJ : ∀ i, ∑ x ∈ S,
      ‖lagJApply (s.h t) c d (fun j _ => s.lag t j) i x‖ ^ 2 ≤
        4 * (2 * G) ^ 2 * (T * R * U ^ 2 + D ^ 2 * U ^ 2 * H) +
          2 * (G ^ 2 + I) ^ 2 * R ^ 2 * U ^ 2 * H := by
    intro i
    exact lagJApply_const_array_sq_le S (s.h t) c d (fun j => s.lag t j)
      R H T D U (2 * G) (G ^ 2 + I) hR hH hT hD hU
      (mul_nonneg (by norm_num) hG) (add_nonneg (sq_nonneg G) hI)
      hrow hfour hTstar hdiag hlag hcoeff hcoeff' i
  calc
    ∑ x ∈ S, ‖lagForcingScaled t s z i x‖ ^ 2 ≤
        2 * ∑ x ∈ S, ‖lagDirectScaled t s z i x‖ ^ 2 +
          2 * ∑ x ∈ S, ‖lagJApply (s.h t) c d (fun j _ => s.lag t j) i x‖ ^ 2 := by
      simpa [lagForcingScaled, α, c, d] using
        (sum_norm_add_sq_le S (lagDirectScaled t s z i)
          (lagJApply (s.h t) c d (fun j _ => s.lag t j) i))
    _ ≤ 2 * ((G + Z * I) ^ 2 / t * H) +
        2 * (4 * (2 * G) ^ 2 * (T * R * U ^ 2 + D ^ 2 * U ^ 2 * H) +
          2 * (G ^ 2 + I) ^ 2 * R ^ 2 * U ^ 2 * H) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hdirect i) (by positivity))
        (mul_le_mul_of_nonneg_left (hJ i) (by positivity))

lemma lag_scalarSchur_mulVec_eq {P : Type*} [Fintype P] [DecidableEq P]
    (A : AndersonAC.S45.CMat P) (x : P) (u z : P → ℂ) (hAu : A *ᵥ u = z)
    (ha : A x x ≠ 0) :
    ∀ i : AndersonAC.S45.survivors x,
      (AndersonAC.S45.scalarSchur A x *ᵥ (fun j => u j.val)) i =
        z i.val - A i.val x * (A x x)⁻¹ * z x := by
  let Rset := AndersonAC.S45.survivors x
  let R : Type _ := (↑Rset : Type _)
  have hattach (f : P → ℂ) : (∑ j : R, f j.val) = ∑ j ∈ Rset, f j := by
    simpa [R, Rset] using (Finset.sum_attach (s := Rset) (f := f))
  have hsplit (f : P → ℂ) :
      (∑ j : P, f j) = (∑ j : R, f j.val) + f x := by
    rw [← Finset.univ.sum_erase_add f (Finset.mem_univ x)]
    simpa [Rset, AndersonAC.S45.survivors] using
      congrArg (fun a : ℂ => a + f x) (hattach f).symm
  intro i
  have hrowi : (∑ j : P, A i.val j * u j) = z i.val := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hAu i.val
  have hrowx : (∑ j : P, A x j * u j) = z x := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hAu x
  have hsplit_i := hsplit (fun j => A i.val j * u j)
  have hsplit_x := hsplit (fun j => A x j * u j)
  rw [hrowi] at hsplit_i
  rw [hrowx] at hsplit_x
  have hsum_i : (∑ j : R, A i.val j.val * u j.val) =
      z i.val - A i.val x * u x := by
    calc
      (∑ j : R, A i.val j.val * u j.val) =
          ((∑ j : R, A i.val j.val * u j.val) + A i.val x * u x) -
            A i.val x * u x := by ring
      _ = z i.val - A i.val x * u x := by rw [← hsplit_i]
  have hsum_x : (∑ j : R, A x j.val * u j.val) = z x - A x x * u x := by
    calc
      (∑ j : R, A x j.val * u j.val) =
          ((∑ j : R, A x j.val * u j.val) + A x x * u x) - A x x * u x := by ring
      _ = z x - A x x * u x := by rw [← hsplit_x]
  have hfact :
      (∑ j : R, (A i.val x * (A x x)⁻¹ * A x j.val) * u j.val) =
        A i.val x * (A x x)⁻¹ * (∑ j : R, A x j.val * u j.val) := by
    calc
      _ = ∑ j : R, (A i.val x * (A x x)⁻¹) * (A x j.val * u j.val) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [← Finset.mul_sum]
  calc
    (AndersonAC.S45.scalarSchur A x *ᵥ (fun j => u j.val)) i =
        (∑ j : R, A i.val j.val * u j.val) -
          A i.val x * (A x x)⁻¹ * (∑ j : R, A x j.val * u j.val) := by
      simp only [AndersonAC.S45.scalarSchur, Matrix.mulVec, dotProduct]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, hfact]
    _ = z i.val - A i.val x * (A x x)⁻¹ * z x := by
      rw [hsum_i, hsum_x]
      field_simp [ha]
      ring

lemma lag_restrict_mulVec_apply {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (M : AndersonAC.S45.CMat P) (v : S → ℂ) (i : S) :
    (AndersonAC.S45.restrict M S *ᵥ v) i =
      (M *ᵥ fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0) i.val := by
  classical
  let f : P → ℂ := fun j => if hj : j ∈ S then M i.val j * v ⟨j, hj⟩ else 0
  have hsub : (∑ j ∈ S, f j) = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j hj hjnot
    simp [f, hjnot]
  have hattach : (∑ j : S, M i.val j.val * v j) = ∑ j ∈ S, f j := by
    calc
      ∑ j : S, M i.val j.val * v j = ∑ j : S, f j.val := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [f, j.property]
      _ = ∑ j ∈ S, f j := Finset.sum_attach (s := S) (f := f)
  calc
    (AndersonAC.S45.restrict M S *ᵥ v) i =
        ∑ j : S, M i.val j.val * v j := by
          simp [Matrix.mulVec, dotProduct, AndersonAC.S45.restrict]
    _ = ∑ j ∈ S, f j := hattach
    _ = ∑ j, f j := hsub
    _ = (M *ᵥ fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0) i.val := by
          simp [Matrix.mulVec, dotProduct, f]

lemma lag_sum_univ_split {P : Type*} [Fintype P] [DecidableEq P]
    (x : P) (f : P → ℂ) :
    (∑ j : P, f j) = (∑ j : AndersonAC.S45.survivors x, f j.val) + f x := by
  let S := AndersonAC.S45.survivors x
  let R : Type _ := (↑S : Type _)
  have hattach : (∑ j : R, f j.val) = ∑ j ∈ S, f j := by
    simpa [R, S] using (Finset.sum_attach (s := S) (f := f))
  rw [← Finset.univ.sum_erase_add f (Finset.mem_univ x)]
  simpa [R, S, AndersonAC.S45.survivors] using
    congrArg (fun a : ℂ => a + f x) hattach.symm


end AndersonAC.AgentS45.LagSupport
