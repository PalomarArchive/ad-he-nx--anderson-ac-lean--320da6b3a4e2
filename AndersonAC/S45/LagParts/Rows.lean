module

-- Adapted from LagSupport by Yao Xu (Apache 2.0), with the estimates separated.
public import AndersonAC.S45.Definitions
public import AndersonAC.S45.RecordsProof
public import AndersonAC.S45.SchurProof
public import AndersonAC.S45.SweepEndpointProof
public import AndersonAC.S45.GammaProof
public import AndersonAC.S45.PrestateProof
public import AndersonAC.S45.OverlapLemmas

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
set_option maxHeartbeats 5000000

/-! Row estimates for the transformed lag increment in Lemma 4.6.
The quantity `AndersonAC.S45.arrayA2sq` controls the sum of squares in each row. -/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

namespace AndersonAC.AgentS45.LagSupport

open AndersonAC.S45

lemma arrayA2sq_le_of_rows {P : Type*} [Fintype P]
    (S : Finset P) (Y : P → P → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ x ∈ S, ‖Y i x‖ ^ 2 ≤ B) :
    AndersonAC.S45.arrayA2sq S Y ≤ B := by
  rw [AndersonAC.S45.arrayA2sq, pi_norm_le_iff_of_nonneg hB]
  intro i
  have hnonneg : 0 ≤ ∑ x ∈ S, ‖Y i x‖ ^ 2 := by
    apply Finset.sum_nonneg
    intro x hx
    exact sq_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hrow i

lemma arrayA2sq_row_le {P : Type*} [Fintype P]
    (S : Finset P) (Y : P → P → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hY : AndersonAC.S45.arrayA2sq S Y ≤ B) (i : P) :
    ∑ x ∈ S, ‖Y i x‖ ^ 2 ≤ B := by
  have hi := (pi_norm_le_iff_of_nonneg hB).1 hY i
  have hnonneg : 0 ≤ ∑ x ∈ S, ‖Y i x‖ ^ 2 := by
    apply Finset.sum_nonneg
    intro x hx
    exact sq_nonneg _
  simpa only [AndersonAC.S45.arrayA2sq, Real.norm_eq_abs,
    abs_of_nonneg hnonneg] using hi

lemma rowSum_le_rowNorm {P : Type*} [Fintype P]
    (A : AndersonAC.S45.CMat P) (i : P) :
    ∑ j, ‖A i j‖ ≤ AndersonAC.S45.rowNorm A := by
  have hfun : ‖fun k => AndersonAC.S45.l1 (A k)‖ ≤
      AndersonAC.S45.rowNorm A := le_rfl
  have hi := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).1 hfun i
  have hnonneg : 0 ≤ ∑ j, ‖A i j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  simpa [AndersonAC.S45.rowNorm, AndersonAC.S45.l1, Real.norm_eq_abs,
    abs_of_nonneg hnonneg] using hi

lemma matrix_pi_norm_mulVec_le {P : Type*} [Fintype P]
    (A : AndersonAC.S45.CMat P) (v : P → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ L) :
    ‖A *ᵥ v‖ ≤ L * ‖v‖ := by
  have hv : ∀ j, ‖v j‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).1 le_rfl
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg _))).2
  intro i
  calc
    ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
      change ‖∑ j, A i j * v j‖ ≤ _
      calc
        ‖∑ j, A i j * v j‖ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
        _ = ∑ j, ‖A i j‖ * ‖v j‖ := by simp [norm_mul]
    _ ≤ ∑ j, ‖A i j‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
    _ = (∑ j, ‖A i j‖) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _)

lemma lag_matrix_entry_norm_le {P : Type*} [Fintype P] [DecidableEq P]
    (A : AndersonAC.S45.CMat P) (i j : P) : ‖A i j‖ ≤ ‖A‖ := by
  let v := EuclideanSpace.single j (1 : ℂ)
  have hcoord : ‖A i j‖ ≤
      ‖(EuclideanSpace.equiv P ℂ).symm (A *ᵥ v.ofLp)‖ := by
    have h := PiLp.norm_apply_le
      ((EuclideanSpace.equiv P ℂ).symm (A *ᵥ v.ofLp)) i
    simpa [v, EuclideanSpace.equiv, Matrix.mulVec] using h
  have hmul := Matrix.l2_opNorm_mulVec A v
  have hv : ‖v‖ = 1 := by simp [v]
  calc
    ‖A i j‖ ≤ ‖(EuclideanSpace.equiv P ℂ).symm (A *ᵥ v.ofLp)‖ := hcoord
    _ ≤ ‖A‖ * ‖v‖ := hmul
    _ = ‖A‖ := by rw [hv, mul_one]

lemma weighted_sum_sq_le {α : Type*} (s : Finset α) (w b : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * b i) ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * b i ^ 2 := by
  have hg : ∀ i ∈ s, 0 ≤ w i * b i ^ 2 := fun i hi =>
    mul_nonneg (hw i hi) (sq_nonneg _)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => w i * b i) (f := w) (g := fun i => w i * b i ^ 2)
    hw hg (fun i hi => calc
      (w i * b i) ^ 2 = w i * (w i * b i ^ 2) := by ring
      _ ≤ _ := le_rfl)
  simpa only [mul_assoc] using h

lemma lag_weighted_schur_norm_le {P : Type*} [Fintype P] [DecidableEq P]
    (A : AndersonAC.S45.CMat P) (w : P → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hw : ∀ i, 0 < w i)
    (hrow : ∀ i, ∑ j, ‖A i j‖ * w j ≤ L * w i)
    (hcol : ∀ j, ∑ i, w i * ‖A i j‖ ≤ L * w j) :
    ‖A‖ ≤ L := by
  apply opNorm_le_of_sq A L hL
  intro v
  let a : P → P → ℝ := fun i j => ‖A i j‖ * w j
  let b : P → P → ℝ := fun i j => ‖v j‖ / w j
  let c : P → ℝ := fun i => ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 / w j
  have ha : ∀ i j, 0 ≤ a i j := fun _ _ => mul_nonneg (norm_nonneg _) (le_of_lt (hw _))
  have hc : ∀ i, 0 ≤ c i := by
    intro i
    apply Finset.sum_nonneg
    intro j _
    exact div_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (le_of_lt (hw j))
  have hab : ∀ i, (∑ j, a i j) ≤ L * w i := hrow
  have hsumprod : ∀ i,
      (∑ j, a i j * b i j) = ∑ j, ‖A i j‖ * ‖v j‖ := by
    intro i
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a, b]
    field_simp [ne_of_gt (hw j)]
  have hsumSq : ∀ i, (∑ j, a i j * b i j ^ 2) = c i := by
    intro i
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a, b, c]
    field_simp [ne_of_gt (hw j)]
  have hpoint : ∀ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ L * w i * c i := by
    intro i
    have hnorm : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
      change ‖∑ j, A i j * v j‖ ≤ _
      calc
        ‖∑ j, A i j * v j‖ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
        _ = ∑ j, ‖A i j‖ * ‖v j‖ := by simp [norm_mul]
    have hcs := weighted_sum_sq_le Finset.univ (a i) (b i)
      (fun j _ => ha i j)
    have hcs' : (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 ≤ L * w i * c i := by
      rw [← hsumprod i]
      calc
        (∑ j, a i j * b i j) ^ 2 ≤
            (∑ j, a i j) * ∑ j, a i j * b i j ^ 2 := hcs
        _ ≤ (L * w i) * ∑ j, a i j * b i j ^ 2 :=
          mul_le_mul_of_nonneg_right (hab i)
            (Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (sq_nonneg _))
        _ = L * w i * c i := by rw [hsumSq i]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm |>.trans hcs'
  calc
    (∑ i, ‖(A *ᵥ v) i‖ ^ 2) ≤ ∑ i, L * w i * c i :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = L * ∑ j, (∑ i, w i * ‖A i j‖) * ‖v j‖ ^ 2 / w j := by
      calc
        (∑ i, L * w i * c i) =
            ∑ i, ∑ j, (L * w i) * (‖A i j‖ * ‖v j‖ ^ 2 / w j) := by
              apply Finset.sum_congr rfl
              intro i _
              dsimp [c]
              rw [Finset.mul_sum]
        _ = ∑ j, ∑ i, (L * w i) * (‖A i j‖ * ‖v j‖ ^ 2 / w j) :=
          Finset.sum_comm
        _ = ∑ j, L * ((∑ i, w i * ‖A i j‖) * ‖v j‖ ^ 2 / w j) := by
          apply Finset.sum_congr rfl
          intro j _
          calc
            (∑ i, (L * w i) * (‖A i j‖ * ‖v j‖ ^ 2 / w j)) =
                (L * ‖v j‖ ^ 2 / w j) * ∑ i, w i * ‖A i j‖ := by
                  calc
                    _ = ∑ i, (L * ‖v j‖ ^ 2 / w j) * (w i * ‖A i j‖) := by
                      apply Finset.sum_congr rfl
                      intro i _
                      ring
                    _ = _ := by rw [← Finset.mul_sum]
            _ = L * ((∑ i, w i * ‖A i j‖) * ‖v j‖ ^ 2 / w j) := by ring
        _ = L * ∑ j, (∑ i, w i * ‖A i j‖) * ‖v j‖ ^ 2 / w j := by
          rw [← Finset.mul_sum]
    _ ≤ L * ∑ j, (L * w j) * ‖v j‖ ^ 2 / w j := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply Finset.sum_le_sum
      intro j _
      have hmul := mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg (‖v j‖))
      exact div_le_div_of_nonneg_right hmul (le_of_lt (hw j))
    _ = L ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
      have hcollapse :
          (∑ j, (L * w j) * ‖v j‖ ^ 2 / w j) = L * ∑ j, ‖v j‖ ^ 2 := by
        calc
          (∑ j, (L * w j) * ‖v j‖ ^ 2 / w j) =
              ∑ j, L * ‖v j‖ ^ 2 := by
                apply Finset.sum_congr rfl
                intro j _
                field_simp [ne_of_gt (hw j)]
          _ = L * ∑ j, ‖v j‖ ^ 2 := by rw [Finset.mul_sum]
      calc
        L * ∑ j, (L * w j) * ‖v j‖ ^ 2 / w j =
            L * (L * ∑ j, ‖v j‖ ^ 2) := by rw [hcollapse]
        _ = _ := by ring

lemma lag_unit_small_perturbation {R : Type*} [Fintype R] [DecidableEq R]
    (B J M A : Matrix R R ℂ) (L K : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hsmall : L * K < 1)
    (hupdate : A = B - J)
    (hMB : ∀ v i, (M *ᵥ (B *ᵥ v)) i = v i)
    (hMrow : ∀ i, ∑ j, ‖M i j‖ ≤ L)
    (hJrow : ∀ i, ∑ j, ‖J i j‖ ≤ K) :
    IsUnit A := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have hMBmat : M * B = 1 := by
    ext i j
    have h := hMB (Pi.single j 1) i
    rw [Matrix.mulVec_mulVec] at h
    change (M * B) i j = if i = j then 1 else 0
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  intro v w hvw
  have hzero : A *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw]
    simp
  have hMA : M * A = 1 - M * J := by
    rw [hupdate, Matrix.mul_sub, hMBmat]
  have hAprod : (M * A) *ᵥ (v - w) = 0 := by
    calc
      (M * A) *ᵥ (v - w) = M *ᵥ (A *ᵥ (v - w)) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero]; simp
  have hIminus : (1 - M * J) *ᵥ (v - w) = 0 := by rw [← hMA]; exact hAprod
  have hsubzero : (v - w) - (M * J) *ᵥ (v - w) = 0 := by
    simpa [Matrix.sub_mulVec] using hIminus
  have hdiff : v - w = M *ᵥ (J *ᵥ (v - w)) := by
    calc
      v - w = (M * J) *ᵥ (v - w) := sub_eq_zero.mp hsubzero
      _ = M *ᵥ (J *ᵥ (v - w)) := by rw [Matrix.mulVec_mulVec]
  have hJbound := matrix_pi_norm_mulVec_le J (v - w) K hK hJrow
  have hMbound := matrix_pi_norm_mulVec_le M (J *ᵥ (v - w)) L hL hMrow
  have hnorm : ‖v - w‖ ≤ L * K * ‖v - w‖ := by
    calc
      ‖v - w‖ = ‖M *ᵥ (J *ᵥ (v - w))‖ := by rw [← hdiff]
      _ ≤ L * ‖J *ᵥ (v - w)‖ := hMbound
      _ ≤ L * (K * ‖v - w‖) := mul_le_mul_of_nonneg_left hJbound hL
      _ = L * K * ‖v - w‖ := by ring
  have hzeroNorm : ‖v - w‖ = 0 := by nlinarith [norm_nonneg (v - w)]
  have hdiffZero : v - w = 0 := norm_eq_zero.mp hzeroNorm
  exact sub_eq_zero.mp hdiffZero

lemma sum_norm_add_sq_le {α : Type*} (s : Finset α)
    (u v : α → ℂ) :
    (∑ i ∈ s, ‖u i + v i‖ ^ 2) ≤
      2 * ∑ i ∈ s, ‖u i‖ ^ 2 + 2 * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  calc
    ∑ i ∈ s, ‖u i + v i‖ ^ 2 ≤ ∑ i ∈ s, (‖u i‖ + ‖v i‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
        (norm_add_le _ _)
    _ ≤ 2 * ∑ i ∈ s, ‖u i‖ ^ 2 + 2 * ∑ i ∈ s, ‖v i‖ ^ 2 := by
      calc
        ∑ i ∈ s, (‖u i‖ + ‖v i‖) ^ 2 ≤
            ∑ i ∈ s, (2 * ‖u i‖ ^ 2 + 2 * ‖v i‖ ^ 2) := by
              apply Finset.sum_le_sum
              intro i hi
              nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]
        _ = 2 * ∑ i ∈ s, ‖u i‖ ^ 2 + 2 * ∑ i ∈ s, ‖v i‖ ^ 2 := by
              simp_rw [Finset.sum_add_distrib, Finset.mul_sum]

lemma matrix_array_sq_le {P : Type*} [Fintype P]
    (S : Finset P) (A : AndersonAC.S45.CMat P) (Y : P → P → ℂ) (L B : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hA : ∀ i, ∑ j, ‖A i j‖ ≤ L)
    (hY : ∀ j, ∑ x ∈ S, ‖Y j x‖ ^ 2 ≤ B) :
    ∀ i, ∑ x ∈ S, ‖(A *ᵥ fun j => Y j x) i‖ ^ 2 ≤ L ^ 2 * B := by
  intro i
  let a : P → ℝ := fun j => ‖A i j‖
  have ha : ∀ j, 0 ≤ a j := fun j => norm_nonneg _
  have hrowA : ∑ j, a j ≤ L := by simpa [a] using hA i
  have hx : ∀ x, ‖(A *ᵥ fun j => Y j x) i‖ ^ 2 ≤
      L * ∑ j, a j * ‖Y j x‖ ^ 2 := by
    intro x
    change ‖∑ j, A i j * Y j x‖ ^ 2 ≤ _
    have hsum : ‖∑ j, A i j * Y j x‖ ≤ ∑ j, a j * ‖Y j x‖ := by
      calc
        ‖∑ j, A i j * Y j x‖ ≤ ∑ j, ‖A i j * Y j x‖ := norm_sum_le _ _
        _ = ∑ j, a j * ‖Y j x‖ := by simp [a]
    have hcs := weighted_sum_sq_le Finset.univ a (fun j => ‖Y j x‖)
      (fun j _ => ha j)
    have hnonneg : 0 ≤ ∑ j, a j * ‖Y j x‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (sq_nonneg _)
    have hsum' : (∑ j, a j * ‖Y j x‖) ^ 2 ≤
        L * ∑ j, a j * ‖Y j x‖ ^ 2 := by
      calc
        (∑ j, a j * ‖Y j x‖) ^ 2 ≤
            (∑ j, a j) * ∑ j, a j * ‖Y j x‖ ^ 2 := hcs
        _ ≤ L * ∑ j, a j * ‖Y j x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hrowA hnonneg
    have hwt : 0 ≤ ∑ j, a j * ‖Y j x‖ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (norm_nonneg _)
    have hsq := (sq_le_sq₀ (norm_nonneg _) hwt).2 hsum
    exact hsq.trans hsum'
  have hpoint : ∀ x, ‖(A *ᵥ fun j => Y j x) i‖ ^ 2 ≤
      L * ∑ j, a j * ‖Y j x‖ ^ 2 := hx
  calc
    ∑ x ∈ S, ‖(A *ᵥ fun j => Y j x) i‖ ^ 2 ≤
        ∑ x ∈ S, L * ∑ j, a j * ‖Y j x‖ ^ 2 := by
          exact Finset.sum_le_sum fun x hx => hpoint x
    _ = L * ∑ x ∈ S, ∑ j, a j * ‖Y j x‖ ^ 2 := by
          rw [← Finset.mul_sum]
    _ = L * ∑ j, a j * ∑ x ∈ S, ‖Y j x‖ ^ 2 := by
          rw [Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [← Finset.mul_sum]
    _ ≤ L * (L * B) := by
          apply mul_le_mul_of_nonneg_left _ hL
          calc
            ∑ j, a j * ∑ x ∈ S, ‖Y j x‖ ^ 2 ≤ ∑ j, a j * B := by
              apply Finset.sum_le_sum
              intro j hj
              exact mul_le_mul_of_nonneg_left (hY j) (ha j)
            _ = (∑ j, a j) * B := by rw [← Finset.sum_mul]
            _ ≤ L * B := mul_le_mul_of_nonneg_right hrowA hB
    _ = L ^ 2 * B := by ring

lemma matrix_l2sq_mulVec_le {P : Type*} [Fintype P] [DecidableEq P]
    (A : AndersonAC.S45.CMat P) (v : P → ℂ) :
    (∑ i, ‖(A *ᵥ v) i‖ ^ 2) ≤ ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  let vE : EuclideanSpace ℂ P := (EuclideanSpace.equiv P ℂ).symm v
  have hnorm := A.l2_opNorm_mulVec vE
  have hnorm2 : ‖(EuclideanSpace.equiv P ℂ).symm (A *ᵥ vE)‖ ^ 2 ≤
      (‖A‖ * ‖vE‖) ^ 2 := by
    exact (sq_le_sq₀ (a := ‖(EuclideanSpace.equiv P ℂ).symm (A *ᵥ vE)‖)
      (b := ‖A‖ * ‖vE‖) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hnorm
  have hin : ‖vE‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [vE]
  have hout : ‖(EuclideanSpace.equiv P ℂ).symm (A *ᵥ vE)‖ ^ 2 =
      ∑ i, ‖(A *ᵥ v) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [vE, EuclideanSpace.equiv, Matrix.mulVec]
  calc
    (∑ i, ‖(A *ᵥ v) i‖ ^ 2) = ‖(EuclideanSpace.equiv P ℂ).symm (A *ᵥ vE)‖ ^ 2 := hout.symm
    _ ≤ (‖A‖ * ‖vE‖) ^ 2 := hnorm2
    _ = ‖A‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 := by rw [← hin]; ring

lemma diagonal_h_mulVec {P : Type*} [Fintype P] [DecidableEq P]
    (h : AndersonAC.S45.CMat P) (u : P → ℂ) (i x : P) :
    (((diagonal (fun j => h i j) * h) *ᵥ (diagonal (fun j => h i j) *ᵥ u)) x) =
      h i x * ∑ j, h x j * h i j * u j := by
  have hdu (j : P) : (diagonal (fun k => h i k) *ᵥ u) j = h i j * u j := by
    rw [Matrix.mulVec_apply_eq_sum]
    simp [diagonal_apply]
  calc
    _ = ∑ j, ((diagonal (fun k => h i k) * h) x j) *
        (diagonal (fun k => h i k) *ᵥ u) j := by rfl
    _ = ∑ j, (h i x * h x j) * (h i j * u j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Matrix.mul_apply, diagonal_apply, hdu]
    _ = h i x * ∑ j, h x j * h i j * u j := by
      calc
        _ = ∑ j, h i x * (h x j * (h i j * u j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = h i x * ∑ j, h x j * h i j * u j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring

lemma diagonal_mulVec_apply {P : Type*} [Fintype P] [DecidableEq P]
    (v u : P → ℂ) (i : P) : (diagonal v *ᵥ u) i = v i * u i := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp [diagonal_apply]

lemma sum_subset_univ_le {P : Type*} [Fintype P]
    (S : Finset P) (f : P → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ S, f x) ≤ ∑ x, f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun x hxS hxU => hf x)

def lagJLinear {P : Type*} [Fintype P] [DecidableEq P]
    (h : AndersonAC.S45.CMat P) (c : P → ℂ) (W : P → P → ℂ)
    (i x : P) : ℂ :=
  if i = x then 0 else
    c x * h i x * ∑ j, (if j = x then 0 else h i j * h x j * W j x)

def lagJQuadratic {P : Type*} [Fintype P] [DecidableEq P]
    (h : AndersonAC.S45.CMat P) (d : P → ℂ) (W : P → P → ℂ)
    (i x : P) : ℂ :=
  if i = x then 0 else
    d x * h i x ^ 2 * ∑ j, (if j = x then 0 else h x j ^ 2 * W j x)

def lagJApply {P : Type*} [Fintype P] [DecidableEq P]
    (h : AndersonAC.S45.CMat P) (c d : P → ℂ) (W : P → P → ℂ)
    (i x : P) : ℂ :=
  lagJLinear h c W i x + lagJQuadratic h d W i x

lemma sum_ite_mul_left {P : Type*} [Fintype P] [DecidableEq P]
    (x : P) (a : ℂ) (f : P → ℂ) :
    (∑ j, (if j = x then (0 : ℂ) else a * f j)) =
      a * (∑ j, (if j = x then (0 : ℂ) else f j)) := by
  classical
  calc
    ∑ j, (if j = x then (0 : ℂ) else a * f j) =
        ∑ j, (a * (if j = x then (0 : ℂ) else f j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hjx : j = x <;> simp [hjx]
    _ = a * (∑ j, (if j = x then (0 : ℂ) else f j)) := by
      rw [← Finset.mul_sum]

lemma sum_ite_eq_sum_sub {P : Type*} [Fintype P] [DecidableEq P]
    (x : P) (f : P → ℂ) :
    (∑ j, (if j = x then (0 : ℂ) else f j)) = (∑ j, f j) - f x := by
  have hs : (∑ j, (if j = x then (0 : ℂ) else f j)) =
      ∑ j ∈ Finset.univ.erase x, f j := by
    calc
      _ = ∑ j, if j ∈ Finset.univ.erase x then f j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hjx : j = x <;> simp [hjx]
      _ = ∑ j ∈ Finset.univ.erase x, f j := Finset.sum_ite_mem_eq _ _
  rw [hs, eq_sub_iff_add_eq]
  exact Finset.sum_erase_add Finset.univ f (Finset.mem_univ x)

lemma lagJLinear_const_decomp {P : Type*} [Fintype P] [DecidableEq P]
    (h : AndersonAC.S45.CMat P) (c : P → ℂ) (u : P → ℂ) (i x : P) :
    lagJLinear h c (fun j _ => u j) i x =
      if i = x then 0 else c x *
        ((((diagonal (fun j => h i j) * h) *ᵥ
          (diagonal (fun j => h i j) *ᵥ u)) x) - h i x ^ 2 * h x x * u x) := by
  by_cases hix : i = x
  · simp [lagJLinear, hix]
  · simp only [lagJLinear, hix]
    rw [sum_ite_eq_sum_sub, diagonal_h_mulVec]
    simp only [ite_false]
    have hsums : (∑ j, h i j * h x j * u j) =
        ∑ j, h x j * h i j * u j := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsums]
    ring

lemma diagonal_u_energy_le {P : Type*} [Fintype P] [DecidableEq P]
    (h : AndersonAC.S45.CMat P) (u : P → ℂ) (R U : ℝ)
    (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hu : ∀ j, ‖u j‖ ≤ U) (i : P) :
    ∑ j, ‖(diagonal (fun k => h i k) *ᵥ u) j‖ ^ 2 ≤ R * U ^ 2 := by
  calc
    ∑ j, ‖(diagonal (fun k => h i k) *ᵥ u) j‖ ^ 2 =
        ∑ j, ‖h i j‖ ^ 2 * ‖u j‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [diagonal_mulVec_apply, norm_mul]
          ring
    _ ≤ ∑ j, ‖h i j‖ ^ 2 * U ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) hU).mpr (hu j)) (sq_nonneg _)
    _ = (∑ j, ‖h i j‖ ^ 2) * U ^ 2 := by rw [← Finset.sum_mul]
    _ ≤ R * U ^ 2 := mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)

lemma diagonal_h_u_energy_le {P : Type*} [Fintype P] [DecidableEq P]
    (h : AndersonAC.S45.CMat P) (u : P → ℂ) (R T U : ℝ)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hTstar : ∀ i, ‖diagonal (fun j => h i j) * h‖ ^ 2 ≤ T)
    (hu : ∀ j, ‖u j‖ ≤ U) (i : P) :
    ∑ x, ‖((diagonal (fun j => h i j) * h) *ᵥ
      (diagonal (fun j => h i j) *ᵥ u)) x‖ ^ 2 ≤ T * R * U ^ 2 := by
  have hdu := diagonal_u_energy_le h u R U hR hU hrow hu i
  calc
    ∑ x, ‖((diagonal (fun j => h i j) * h) *ᵥ
        (diagonal (fun j => h i j) *ᵥ u)) x‖ ^ 2 ≤
      ‖diagonal (fun j => h i j) * h‖ ^ 2 *
        ∑ j, ‖(diagonal (fun j => h i j) *ᵥ u) j‖ ^ 2 :=
      matrix_l2sq_mulVec_le _ _
    _ ≤ ‖diagonal (fun j => h i j) * h‖ ^ 2 * (R * U ^ 2) :=
      mul_le_mul_of_nonneg_left hdu (sq_nonneg _)
    _ ≤ T * (R * U ^ 2) :=
      mul_le_mul_of_nonneg_right (hTstar i) (mul_nonneg hR (sq_nonneg _))
    _ = T * R * U ^ 2 := by ring


end AndersonAC.AgentS45.LagSupport
