module

-- Adapted from LagSupport by Yao Xu (Apache 2.0), with the estimates separated.
public import AndersonAC.S45.LagParts.Inverse

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
set_option maxHeartbeats 5000000
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

namespace AndersonAC.AgentS45.LagSupport

open AndersonAC.S45

lemma lagJApply_array_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (h : AndersonAC.S45.CMat P) (c d : P → ℂ)
    (W : P → P → ℂ) (R H M D A B : ℝ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hfour : ∀ i, ∑ j, ‖h i j‖ ^ 4 ≤ H)
    (hmax : ∀ i j, ‖h i j‖ ^ 2 ≤ M)
    (hcoef : ∀ x, ‖c x‖ ≤ A) (hcoef' : ∀ x, ‖d x‖ ≤ B)
    (hW : ∀ j, ∑ x ∈ S, ‖W j x‖ ^ 2 ≤ D) :
    ∀ i, ∑ x ∈ S, ‖lagJApply h c d W i x‖ ^ 2 ≤
      (2 * A ^ 2 * M * R ^ 2 + 2 * B ^ 2 * R ^ 2 * H) * D := by
  intro i
  have hlin := lagJLinear_array_sq_le S h c W R M D A hR hM hD hA hrow hmax hcoef hW i
  have hquad := lagJQuadratic_array_sq_le S h d W R H D B hR hD hB
    hrow hfour hcoef' hW i
  calc
    ∑ x ∈ S, ‖lagJApply h c d W i x‖ ^ 2 ≤
        2 * ∑ x ∈ S, ‖lagJLinear h c W i x‖ ^ 2 +
          2 * ∑ x ∈ S, ‖lagJQuadratic h d W i x‖ ^ 2 := by
      simpa [lagJApply] using
        (sum_norm_add_sq_le S (lagJLinear h c W i) (lagJQuadratic h d W i))
    _ ≤ 2 * (A ^ 2 * M * R ^ 2 * D) + 2 * (B ^ 2 * R ^ 2 * H * D) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hlin (by positivity))
        (mul_le_mul_of_nonneg_left hquad (by positivity))
    _ = (2 * A ^ 2 * M * R ^ 2 + 2 * B ^ 2 * R ^ 2 * H) * D := by ring

lemma lagJLinear_array_sum_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (h : AndersonAC.S45.CMat P) (c : P → ℂ)
    (W : P → P → ℂ) (R D A : ℝ)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hcoef : ∀ x, ‖c x‖ ≤ A)
    (hW : ∀ j, ∑ x ∈ S, ‖W j x‖ ^ 2 ≤ D) :
    ∀ i, (∑ x ∈ S, ‖lagJLinear h c W i x‖) ^ 2 ≤ A ^ 2 * R ^ 3 * D := by
  intro i
  let f : P × P → ℝ := fun p => ‖h i p.1‖ * ‖h p.1 p.2‖
  let g : P × P → ℝ := fun p => ‖h i p.2‖ * ‖W p.2 p.1‖
  let T : Finset (P × P) := S ×ˢ Finset.univ
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpoint : ∀ x ∈ S, ‖lagJLinear h c W i x‖ ≤
      A * ∑ j, ‖h i x‖ * ‖h x j‖ * ‖h i j‖ * ‖W j x‖ := by
    intro x hx
    by_cases hix : i = x
    · simp [lagJLinear, hix]
      positivity
    · have hinner : ‖∑ j, if j = x then 0 else h i j * h x j * W j x‖ ≤
        ∑ j, ‖h i j‖ * ‖h x j‖ * ‖W j x‖ := by
        calc
          _ ≤ ∑ j, ‖if j = x then (0 : ℂ) else h i j * h x j * W j x‖ := norm_sum_le _ _
          _ ≤ ∑ j, ‖h i j‖ * ‖h x j‖ * ‖W j x‖ := by
            apply Finset.sum_le_sum
            intro j hj
            by_cases hjx : j = x
            · simp [hjx]
              positivity
            · simp [hjx, norm_mul, mul_assoc, mul_left_comm, mul_comm]
      calc
        ‖lagJLinear h c W i x‖ =
            ‖c x * h i x * ∑ j, if j = x then 0 else h i j * h x j * W j x‖ := by
              simp [lagJLinear, hix]
        _ ≤ ‖c x‖ * ‖h i x‖ *
            ‖∑ j, if j = x then 0 else h i j * h x j * W j x‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ A * ‖h i x‖ *
            ∑ j, ‖h i j‖ * ‖h x j‖ * ‖W j x‖ := by
              calc
                ‖c x‖ * ‖h i x‖ *
                    ‖∑ j, if j = x then 0 else h i j * h x j * W j x‖ ≤
                  A * ‖h i x‖ *
                    ‖∑ j, if j = x then 0 else h i j * h x j * W j x‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hcoef x) (norm_nonneg _)) (norm_nonneg _)
                _ ≤ A * ‖h i x‖ *
                    ∑ j, ‖h i j‖ * ‖h x j‖ * ‖W j x‖ :=
                  mul_le_mul_of_nonneg_left hinner (mul_nonneg hA (norm_nonneg _))
        _ = A * ∑ j, ‖h i x‖ * ‖h x j‖ * ‖h i j‖ * ‖W j x‖ := by
              calc
                A * ‖h i x‖ * ∑ j, ‖h i j‖ * ‖h x j‖ * ‖W j x‖ =
                    A * (‖h i x‖ * ∑ j, ‖h i j‖ * ‖h x j‖ * ‖W j x‖) := by ring
                _ = A * ∑ j, ‖h i x‖ * (‖h i j‖ * ‖h x j‖ * ‖W j x‖) := by
                    rw [Finset.mul_sum]
                _ = A * ∑ j, ‖h i x‖ * ‖h x j‖ * ‖h i j‖ * ‖W j x‖ := by
                    congr 1
                    apply Finset.sum_congr rfl
                    intro j hj
                    ring
  have hsumPoint : ∑ x ∈ S, ‖lagJLinear h c W i x‖ ≤
      A * ∑ p ∈ T, f p * g p := by
    calc
      ∑ x ∈ S, ‖lagJLinear h c W i x‖ ≤
          ∑ x ∈ S, A * ∑ j, ‖h i x‖ * ‖h x j‖ * ‖h i j‖ * ‖W j x‖ :=
        Finset.sum_le_sum fun x hx => hpoint x hx
      _ = A * ∑ x ∈ S, ∑ j, ‖h i x‖ * ‖h x j‖ * ‖h i j‖ * ‖W j x‖ := by
        rw [← Finset.mul_sum]
      _ = A * ∑ p ∈ T, f p * g p := by
        congr 1
        dsimp [T]
        rw [← Finset.sum_product']
        apply Finset.sum_congr rfl
        intro p hp
        rcases p with ⟨x, j⟩
        simp [f, g]
        ring
  have hsum_f_sq : ∑ p ∈ T, f p ^ 2 ≤ R ^ 2 := by
    dsimp [T]
    rw [Finset.sum_product]
    calc
      ∑ x ∈ S, ∑ j, f (x, j) ^ 2 ≤ ∑ x ∈ S, ‖h i x‖ ^ 2 * R := by
        apply Finset.sum_le_sum
        intro x hx
        calc
          ∑ j, f (x, j) ^ 2 = ‖h i x‖ ^ 2 * ∑ j, ‖h x j‖ ^ 2 := by
            simp [f, mul_pow, Finset.mul_sum]
          _ ≤ ‖h i x‖ ^ 2 * R :=
            mul_le_mul_of_nonneg_left (hrow x) (sq_nonneg _)
      _ = (∑ x ∈ S, ‖h i x‖ ^ 2) * R := by rw [Finset.sum_mul]
      _ ≤ R ^ 2 := by
        have hsub : ∑ x ∈ S, ‖h i x‖ ^ 2 ≤ R :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun _ _ _ => by positivity)).trans (hrow i)
        nlinarith [hR]
  have hsum_g_sq : ∑ p ∈ T, g p ^ 2 ≤ R * D := by
    dsimp [T]
    rw [Finset.sum_product_right]
    calc
      ∑ j, ∑ x ∈ S, g (x, j) ^ 2 ≤ ∑ j, ‖h i j‖ ^ 2 * D := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          ∑ x ∈ S, g (x, j) ^ 2 = ‖h i j‖ ^ 2 * ∑ x ∈ S, ‖W j x‖ ^ 2 := by
            simp [g, mul_pow, Finset.mul_sum]
          _ ≤ ‖h i j‖ ^ 2 * D :=
            mul_le_mul_of_nonneg_left (hW j) (sq_nonneg _)
      _ = (∑ j, ‖h i j‖ ^ 2) * D := by rw [Finset.sum_mul]
      _ ≤ R * D := mul_le_mul_of_nonneg_right (hrow i) hD
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T f g
  have hsumfg_nonneg : 0 ≤ ∑ p ∈ T, f p * g p :=
    Finset.sum_nonneg fun p hp => mul_nonneg (hf_nonneg p) (hg_nonneg p)
  have hcs' : (∑ p ∈ T, f p * g p) ^ 2 ≤ R ^ 3 * D := by
    calc
      _ ≤ (∑ p ∈ T, f p ^ 2) * ∑ p ∈ T, g p ^ 2 := hcs
      _ ≤ R ^ 2 * (R * D) :=
        mul_le_mul hsum_f_sq hsum_g_sq (Finset.sum_nonneg fun p hp => sq_nonneg (g p))
          (pow_nonneg hR _)
      _ = R ^ 3 * D := by ring
  have hsumlin_nonneg : 0 ≤ ∑ x ∈ S, ‖lagJLinear h c W i x‖ :=
    Finset.sum_nonneg fun x hx => norm_nonneg _
  have hsumfgSq : (∑ p ∈ T, f p * g p) ^ 2 ≤ R ^ 3 * D := hcs'
  calc
    (∑ x ∈ S, ‖lagJLinear h c W i x‖) ^ 2 ≤
        (A * ∑ p ∈ T, f p * g p) ^ 2 :=
      (sq_le_sq₀ hsumlin_nonneg (mul_nonneg hA hsumfg_nonneg)).mpr hsumPoint
    _ ≤ A ^ 2 * R ^ 3 * D := by
      calc
        (A * ∑ p ∈ T, f p * g p) ^ 2 = A ^ 2 * (∑ p ∈ T, f p * g p) ^ 2 := by ring
        _ ≤ A ^ 2 * (R ^ 3 * D) := mul_le_mul_of_nonneg_left hsumfgSq (sq_nonneg A)
        _ = A ^ 2 * R ^ 3 * D := by ring

lemma lagJQuadratic_array_sum_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (h : AndersonAC.S45.CMat P) (d : P → ℂ)
    (W : P → P → ℂ) (R D B : ℝ)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hcoef : ∀ x, ‖d x‖ ≤ B)
    (hW : ∀ j, ∑ x ∈ S, ‖W j x‖ ^ 2 ≤ D) :
    ∀ i, (∑ x ∈ S, ‖lagJQuadratic h d W i x‖) ^ 2 ≤ B ^ 2 * R ^ 4 * D := by
  intro i
  let F : P → P → ℝ := fun k j => ‖h k j‖ ^ 2
  have hWpoint : ∀ j x, x ∈ S → ‖W j x‖ ≤ Real.sqrt D := by
    intro j x hx
    have hs : ‖W j x‖ ^ 2 ≤ D := (Finset.single_le_sum
      (fun y hy => sq_nonneg (‖W j y‖)) hx).trans (hW j)
    have hs' : ‖W j x‖ ^ 2 ≤ (Real.sqrt D) ^ 2 := by
      rw [Real.sq_sqrt hD]
      exact hs
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hs'
  have hinner : ∀ x ∈ S,
      ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ ≤ R * Real.sqrt D := by
    intro x hx
    calc
      ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ ≤
          ∑ j, ‖if j = x then 0 else h x j ^ 2 * W j x‖ := norm_sum_le _ _
      _ ≤ ∑ j, F x j * Real.sqrt D := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases hjx : j = x
        · simp [hjx]
          positivity
        · calc
            ‖if j = x then (0 : ℂ) else h x j ^ 2 * W j x‖ =
                F x j * ‖W j x‖ := by simp [hjx, F, pow_two]
            _ ≤ F x j * Real.sqrt D :=
              mul_le_mul_of_nonneg_left (hWpoint j x hx) (sq_nonneg _)
      _ = (∑ j, F x j) * Real.sqrt D := by rw [Finset.sum_mul]
      _ ≤ R * Real.sqrt D :=
        mul_le_mul_of_nonneg_right (hrow x) (Real.sqrt_nonneg _)
  have hpoint : ∀ x ∈ S, ‖lagJQuadratic h d W i x‖ ≤
      B * ‖h i x‖ ^ 2 * (R * Real.sqrt D) := by
    intro x hx
    by_cases hix : i = x
    · simp [lagJQuadratic, hix]
      positivity
    · calc
        ‖lagJQuadratic h d W i x‖ =
            ‖d x * h i x ^ 2 * ∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ := by
              simp [lagJQuadratic, hix]
        _ = ‖d x‖ * ‖h i x‖ ^ 2 *
            ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ := by
              rw [norm_mul, norm_mul, norm_pow]
        _ ≤ B * ‖h i x‖ ^ 2 * (R * Real.sqrt D) := by
              calc
                ‖d x‖ * ‖h i x‖ ^ 2 *
                    ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ ≤
                  B * ‖h i x‖ ^ 2 *
                    ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hcoef x) (sq_nonneg _)) (norm_nonneg _)
                _ ≤ B * ‖h i x‖ ^ 2 * (R * Real.sqrt D) :=
                  mul_le_mul_of_nonneg_left (hinner x hx)
                    (mul_nonneg hB (sq_nonneg _))
  have hfactor : 0 ≤ B * R * Real.sqrt D :=
    mul_nonneg (mul_nonneg hB hR) (Real.sqrt_nonneg _)
  have hsubset : ∑ x ∈ S, ‖h i x‖ ^ 2 ≤ R :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => by positivity)).trans (hrow i)
  have hsum : ∑ x ∈ S, ‖lagJQuadratic h d W i x‖ ≤
      B * R ^ 2 * Real.sqrt D := by
    calc
      ∑ x ∈ S, ‖lagJQuadratic h d W i x‖ ≤
          ∑ x ∈ S, (B * R * Real.sqrt D) * ‖h i x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro x hx
        calc
          ‖lagJQuadratic h d W i x‖ ≤ B * ‖h i x‖ ^ 2 * (R * Real.sqrt D) := hpoint x hx
          _ = (B * R * Real.sqrt D) * ‖h i x‖ ^ 2 := by ring
      _ = (B * R * Real.sqrt D) * ∑ x ∈ S, ‖h i x‖ ^ 2 := by
        rw [← Finset.mul_sum]
      _ ≤ (B * R * Real.sqrt D) * R :=
        mul_le_mul_of_nonneg_left hsubset hfactor
      _ = B * R ^ 2 * Real.sqrt D := by ring
  have hsumNonneg : 0 ≤ ∑ x ∈ S, ‖lagJQuadratic h d W i x‖ :=
    Finset.sum_nonneg fun x hx => norm_nonneg _
  have hrightNonneg : 0 ≤ B * R ^ 2 * Real.sqrt D :=
    mul_nonneg (mul_nonneg hB (sq_nonneg _)) (Real.sqrt_nonneg _)
  have hsumSq := (sq_le_sq₀ hsumNonneg hrightNonneg).mpr hsum
  calc
    (∑ x ∈ S, ‖lagJQuadratic h d W i x‖) ^ 2 ≤
        (B * R ^ 2 * Real.sqrt D) ^ 2 := hsumSq
    _ = B ^ 2 * R ^ 4 * D := by
      calc
        (B * R ^ 2 * Real.sqrt D) ^ 2 = B ^ 2 * R ^ 4 * (Real.sqrt D) ^ 2 := by ring
        _ = B ^ 2 * R ^ 4 * D := by rw [Real.sq_sqrt hD]

lemma lagJApply_array_sum_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (h : AndersonAC.S45.CMat P) (c d : P → ℂ)
    (W : P → P → ℂ) (R D A B : ℝ)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hcoef : ∀ x, ‖c x‖ ≤ A) (hcoef' : ∀ x, ‖d x‖ ≤ B)
    (hW : ∀ j, ∑ x ∈ S, ‖W j x‖ ^ 2 ≤ D) :
    ∀ i, (∑ x ∈ S, ‖lagJApply h c d W i x‖) ^ 2 ≤
      (2 * A ^ 2 * R ^ 3 + 2 * B ^ 2 * R ^ 4) * D := by
  intro i
  have hlin := lagJLinear_array_sum_sq_le S h c W R D A hR hD hA hrow hcoef hW i
  have hquad := lagJQuadratic_array_sum_sq_le S h d W R D B hR hD hB hrow hcoef' hW i
  have hsumtriangle : ∑ x ∈ S, ‖lagJApply h c d W i x‖ ≤
      (∑ x ∈ S, ‖lagJLinear h c W i x‖) +
        (∑ x ∈ S, ‖lagJQuadratic h d W i x‖) := by
    calc
      ∑ x ∈ S, ‖lagJApply h c d W i x‖ ≤
          ∑ x ∈ S, (‖lagJLinear h c W i x‖ + ‖lagJQuadratic h d W i x‖) := by
        apply Finset.sum_le_sum
        intro x hx
        exact norm_add_le _ _
      _ = (∑ x ∈ S, ‖lagJLinear h c W i x‖) +
          (∑ x ∈ S, ‖lagJQuadratic h d W i x‖) := Finset.sum_add_distrib
  have hsumLinNonneg : 0 ≤ ∑ x ∈ S, ‖lagJLinear h c W i x‖ :=
    Finset.sum_nonneg fun x hx => norm_nonneg _
  have hsumQuadNonneg : 0 ≤ ∑ x ∈ S, ‖lagJQuadratic h d W i x‖ :=
    Finset.sum_nonneg fun x hx => norm_nonneg _
  have hsq : (∑ x ∈ S, ‖lagJApply h c d W i x‖) ^ 2 ≤
      2 * (∑ x ∈ S, ‖lagJLinear h c W i x‖) ^ 2 +
        2 * (∑ x ∈ S, ‖lagJQuadratic h d W i x‖) ^ 2 := by
    have hsq' := (sq_le_sq₀ (Finset.sum_nonneg fun x hx => norm_nonneg _)
      (add_nonneg hsumLinNonneg hsumQuadNonneg)).mpr hsumtriangle
    nlinarith [sq_nonneg ((∑ x ∈ S, ‖lagJLinear h c W i x‖) -
      (∑ x ∈ S, ‖lagJQuadratic h d W i x‖))]
  calc
    (∑ x ∈ S, ‖lagJApply h c d W i x‖) ^ 2 ≤
        2 * (∑ x ∈ S, ‖lagJLinear h c W i x‖) ^ 2 +
          2 * (∑ x ∈ S, ‖lagJQuadratic h d W i x‖) ^ 2 := hsq
    _ ≤ 2 * (A ^ 2 * R ^ 3 * D) + 2 * (B ^ 2 * R ^ 4 * D) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hlin (by positivity))
        (mul_le_mul_of_nonneg_left hquad (by positivity))
    _ = (2 * A ^ 2 * R ^ 3 + 2 * B ^ 2 * R ^ 4) * D := by ring

lemma lag_state_U_apply {P : Type*} [Fintype P] [DecidableEq P]
    (s : AndersonAC.S45.State P) (t : ℝ) :
    s.U t = (Real.sqrt t : ℂ) • s.lag t := by
  ext i
  have h := congrFun (show s.U t = (Real.sqrt t : ℂ) • s.lag t from by
    ext j
    simp [AndersonAC.S45.State.U, AndersonAC.S45.State.z,
      AndersonAC.S45.State.lag, AndersonAC.S45.State.P, Matrix.mulVec_smul]) i
  simpa [Pi.smul_apply, smul_eq_mul] using h

def lagRawForcingScaled {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (z : P → ℝ) (i x : P) : ℂ :=
  lagDirectScaled t s z i x +
    (AndersonAC.S45.Jinc t s x (z x) *ᵥ fun j => s.lag t j) i

lemma lagRawForcingScaled_eq {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (z : P → ℝ) (i x : P) :
    lagRawForcingScaled t s z i x = lagForcingScaled t s z i x := by
  unfold lagRawForcingScaled lagForcingScaled
  congr 1
  exact lagJApply_eq_Jinc t s x (z x) (fun j _ => s.lag t j) i

lemma matrix_family_array_sq_le {P : Type*} [Fintype P]
    (S : Finset P) (A : P → AndersonAC.S45.CMat P)
    (A0 : AndersonAC.S45.CMat P) (Y : P → P → ℂ) (L B : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hA : ∀ x i j, ‖A x i j‖ ≤ ‖A0 i j‖)
    (hA0 : ∀ i, ∑ j, ‖A0 i j‖ ≤ L)
    (hY : ∀ j, ∑ x ∈ S, ‖Y j x‖ ^ 2 ≤ B) :
    ∀ i, ∑ x ∈ S, ‖(A x *ᵥ fun j => Y j x) i‖ ^ 2 ≤ L ^ 2 * B := by
  intro i
  let a : P → P → ℝ := fun x j => ‖A x i j‖
  let b : P → ℝ := fun j => ‖A0 i j‖
  have hab : ∀ x j, 0 ≤ a x j := fun _ _ => norm_nonneg _
  have hrow : ∀ x, ∑ j, a x j ≤ L := by
    intro x
    calc
      ∑ j, a x j ≤ ∑ j, b j := Finset.sum_le_sum fun j _ => hA x i j
      _ ≤ L := by simpa [b] using hA0 i
  have hpoint : ∀ x, ‖(A x *ᵥ fun j => Y j x) i‖ ^ 2 ≤
      L * ∑ j, b j * ‖Y j x‖ ^ 2 := by
    intro x
    have hsum : ‖(A x *ᵥ fun j => Y j x) i‖ ≤
        ∑ j, a x j * ‖Y j x‖ := by
      change ‖∑ j, A x i j * Y j x‖ ≤ _
      calc
        ‖∑ j, A x i j * Y j x‖ ≤ ∑ j, ‖A x i j * Y j x‖ := norm_sum_le _ _
        _ = ∑ j, a x j * ‖Y j x‖ := by simp [a]
    have hcs := weighted_sum_sq_le Finset.univ (a x) (fun j => ‖Y j x‖)
      (fun j _ => hab x j)
    have hweighted : 0 ≤ ∑ j, a x j * ‖Y j x‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hab x j) (sq_nonneg _)
    have hcs' : (∑ j, a x j * ‖Y j x‖) ^ 2 ≤
        L * ∑ j, a x j * ‖Y j x‖ ^ 2 := by
      calc
        _ ≤ (∑ j, a x j) * ∑ j, a x j * ‖Y j x‖ ^ 2 := hcs
        _ ≤ L * ∑ j, a x j * ‖Y j x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow x) hweighted
    have hnormnonneg : 0 ≤ ∑ j, a x j * ‖Y j x‖ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hab x j) (norm_nonneg _)
    have hnormsq := (sq_le_sq₀ (norm_nonneg _) hnormnonneg).mpr hsum
    have hfirst : ‖(A x *ᵥ fun j => Y j x) i‖ ^ 2 ≤
        L * ∑ j, a x j * ‖Y j x‖ ^ 2 := hnormsq.trans hcs'
    calc
      _ ≤ L * ∑ j, a x j * ‖Y j x‖ ^ 2 := hfirst
      _ ≤ L * ∑ j, b j * ‖Y j x‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hL
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hA x i j) (sq_nonneg _)
  calc
    ∑ x ∈ S, ‖(A x *ᵥ fun j => Y j x) i‖ ^ 2 ≤
        ∑ x ∈ S, L * ∑ j, b j * ‖Y j x‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => hpoint x
    _ = L * ∑ x ∈ S, ∑ j, b j * ‖Y j x‖ ^ 2 := by
      rw [← Finset.mul_sum]
    _ = L * ∑ j, ∑ x ∈ S, b j * ‖Y j x‖ ^ 2 := by
      congr 1
      rw [Finset.sum_comm]
    _ = L * ∑ j, b j * ∑ x ∈ S, ‖Y j x‖ ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum]
    _ ≤ L * (L * B) := by
      apply mul_le_mul_of_nonneg_left _ hL
      calc
        ∑ j, b j * ∑ x ∈ S, ‖Y j x‖ ^ 2 ≤ ∑ j, b j * B :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hY j) (norm_nonneg _)
        _ = (∑ j, b j) * B := by rw [← Finset.sum_mul]
        _ ≤ L * B := mul_le_mul_of_nonneg_right (by simpa [b] using hA0 i) hB
    _ = L ^ 2 * B := by ring

lemma lag_recurrence_array_absorb {P : Type*} [Fintype P]
    (S : Finset P) (M : P → AndersonAC.S45.CMat P) (M0 : AndersonAC.S45.CMat P)
    (J : P → AndersonAC.S45.CMat P) (F Y : P → P → ℂ)
    (L η E : ℝ) (hL : 0 ≤ L) (hη : 0 ≤ η) (hE : 0 ≤ E)
    (hsmall : 2 * L ^ 2 * η ≤ 1 / 2)
    (hrec : ∀ i x, x ∈ S → Y i x =
      (M x *ᵥ (fun j => F j x + (J x *ᵥ fun k => Y k x) j)) i)
    (hM : ∀ x i j, ‖M x i j‖ ≤ ‖M0 i j‖)
    (hM0 : ∀ i, ∑ j, ‖M0 i j‖ ≤ L)
    (hF : ∀ i, ∑ x ∈ S, ‖F i x‖ ^ 2 ≤ E)
    (hJ : ∀ i, ∑ x ∈ S, ‖(J x *ᵥ fun k => Y k x) i‖ ^ 2 ≤
      η * AndersonAC.S45.arrayA2sq S Y) :
    AndersonAC.S45.arrayA2sq S Y ≤ 4 * L ^ 2 * E := by
  let V : P → P → ℂ := fun j x => F j x + (J x *ᵥ fun k => Y k x) j
  let D := AndersonAC.S45.arrayA2sq S Y
  have hD : 0 ≤ D := norm_nonneg _
  have hV : ∀ i, ∑ x ∈ S, ‖V i x‖ ^ 2 ≤ 2 * E + 2 * η * D := by
    intro i
    have h := sum_norm_add_sq_le S (fun x => F i x)
      (fun x => (J x *ᵥ fun k => Y k x) i)
    calc
      ∑ x ∈ S, ‖V i x‖ ^ 2 ≤
          2 * ∑ x ∈ S, ‖F i x‖ ^ 2 +
            2 * ∑ x ∈ S, ‖(J x *ᵥ fun k => Y k x) i‖ ^ 2 := by
              simpa [V] using h
      _ ≤ 2 * E + 2 * η * D := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hF i) (by positivity))
          (by simpa [mul_assoc] using
            (mul_le_mul_of_nonneg_left (hJ i) (by norm_num : 0 ≤ (2 : ℝ))))
  have hVnonneg : 0 ≤ 2 * E + 2 * η * D := by positivity
  have hrows : ∀ i, ∑ x ∈ S, ‖Y i x‖ ^ 2 ≤ L ^ 2 * (2 * E + 2 * η * D) := by
    intro i
    calc
      ∑ x ∈ S, ‖Y i x‖ ^ 2 =
          ∑ x ∈ S, ‖(M x *ᵥ fun j => V j x) i‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hrec i x hx]
      _ ≤ L ^ 2 * (2 * E + 2 * η * D) :=
          matrix_family_array_sq_le S M M0 V L (2 * E + 2 * η * D)
            hL hVnonneg hM hM0 hV i
  have hbound : D ≤ L ^ 2 * (2 * E + 2 * η * D) :=
    (arrayA2sq_le_of_rows S Y _ (by positivity) hrows)
  have hmul : 2 * L ^ 2 * η * D ≤ D / 2 := by
    have := mul_le_mul_of_nonneg_right hsmall hD
    nlinarith
  have hbound' : D ≤ 2 * L ^ 2 * E + D / 2 := by
    nlinarith [hbound, hmul]
  nlinarith


end AndersonAC.AgentS45.LagSupport
