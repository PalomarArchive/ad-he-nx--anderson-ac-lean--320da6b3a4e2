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

open AndersonAC.AgentS78
variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
theorem submatrix_norm_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (f : κ → ι) (hf : Function.Injective f) (N : Matrix ι ι ℂ) :
    ‖N.submatrix f f‖ ≤ ‖N‖ := by
  have hP := norm_inclMat_le f hf
  have hPH : ‖(inclMat f)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hP
  rw [← inclMat_block f N]
  calc ‖(inclMat f)ᴴ * N * inclMat f‖ ≤ ‖(inclMat f)ᴴ * N‖ * ‖inclMat f‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(inclMat f)ᴴ‖ * ‖N‖) * 1 := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖N‖) * 1 := by gcongr
    _ = ‖N‖ := by ring

abbrev compressJ (I : Finset ι₀)
    (L_curr : Finset ι₀) (A : S45.CMat L_curr) : S45.CMat I :=
  S45.restrict (S45.pad L_curr A) I

theorem pad_eq_inclMat_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (A : S45.CMat S) :
    S45.pad S A = inclMat (Subtype.val : S → ι) * A * (inclMat (Subtype.val : S → ι))ᴴ := by
  have hsupp : ∀ i j : ι, (∀ k : S, k.1 ≠ i) ∨ (∀ k : S, k.1 ≠ j) → S45.pad S A i j = 0 := by
    intro i j h
    rcases h with h | h
    · have hi : i ∉ S := fun hi => h ⟨i, hi⟩ rfl
      simp [S45.pad, hi]
    · have hj : j ∉ S := fun hj => h ⟨j, hj⟩ rfl
      simp [S45.pad, hj]
  have hsub : (S45.pad S A).submatrix (Subtype.val : S → ι) Subtype.val = A := by
    ext a b; simp [S45.pad, a.2, b.2]
  have hpad := inclMat_pad (Subtype.val : S → ι) Subtype.val_injective (S45.pad S A) hsupp
  rw [hsub] at hpad
  exact hpad.symm

theorem compressJ_norm_le (I : Finset ι₀)
    (L_curr : Finset ι₀) (A : S45.CMat L_curr) :
    ‖compressJ I L_curr A‖ ≤ ‖A‖ := by
  have h1 : ‖compressJ I L_curr A‖ ≤ ‖S45.pad L_curr A‖ :=
    submatrix_norm_le (Subtype.val : I → ι₀) Subtype.val_injective _
  have hsupp : ∀ i j : ι₀, (∀ k : L_curr, k.1 ≠ i) ∨ (∀ k : L_curr, k.1 ≠ j) →
      S45.pad L_curr A i j = 0 := by
    intro i j h
    rcases h with h | h
    · have hi : i ∉ L_curr := fun hi => h ⟨i, hi⟩ rfl
      simp [S45.pad, hi]
    · have hj : j ∉ L_curr := fun hj => h ⟨j, hj⟩ rfl
      simp [S45.pad, hj]
  have hsub : (S45.pad L_curr A).submatrix (Subtype.val : L_curr → ι₀) Subtype.val = A := by
    ext a b; simp [S45.pad, a.2, b.2]
  have h2 := norm_submatrix_of_support (Subtype.val : L_curr → ι₀) Subtype.val_injective
    (S45.pad L_curr A) hsupp
  rw [hsub] at h2
  exact h1.trans h2.symm.le

theorem compressJ_add (I : Finset ι₀)
    (L_curr : Finset ι₀) (A B : S45.CMat L_curr) :
    compressJ I L_curr (A + B) = compressJ I L_curr A + compressJ I L_curr B := by
  ext a b
  simp only [compressJ, S45.restrict, Matrix.submatrix_apply, Matrix.add_apply, S45.pad]
  split_ifs <;> simp

theorem compressJ_zero (I : Finset ι₀)
    (L_curr : Finset ι₀) :
    compressJ I L_curr 0 = 0 := by
  ext a b
  simp only [compressJ, S45.restrict, Matrix.submatrix_apply, Matrix.zero_apply, S45.pad]
  split_ifs <;> rfl

theorem compressJ_sum {ι : Type*} (I : Finset ι₀) (L_curr : Finset ι₀)
    (s : Finset ι) (f : ι → S45.CMat L_curr) :
    compressJ I L_curr (∑ i ∈ s, f i) = ∑ i ∈ s, compressJ I L_curr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [compressJ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, compressJ_add, ih]

theorem compressJ_le_smul_one (I : Finset ι₀)
    (L_curr : Finset ι₀) {A : S45.CMat L_curr} {R : ℝ}
    (hR : 0 ≤ R) (hA : A ≤ R • (1 : S45.CMat L_curr)) :
    compressJ I L_curr A ≤ R • (1 : S45.CMat I) := by
  have hpad : S45.pad L_curr A ≤ R • (1 : S45.CMat ι₀) := by
    rw [pad_eq_inclMat_mul L_curr A]
    have h1 : inclMat (Subtype.val : L_curr → ι₀) * A *
        (inclMat (Subtype.val : L_curr → ι₀))ᴴ ≤
        R • (inclMat (Subtype.val : L_curr → ι₀) *
          (inclMat (Subtype.val : L_curr → ι₀))ᴴ) := by
      rw [Matrix.le_iff] at hA ⊢
      have hconj := hA.conjTranspose_mul_mul_same (inclMat (Subtype.val : L_curr → ι₀))ᴴ
      have heq : ((inclMat (Subtype.val : L_curr → ι₀))ᴴ)ᴴ *
          (R • (1 : S45.CMat L_curr) - A) * (inclMat (Subtype.val : L_curr → ι₀))ᴴ =
          R • (inclMat (Subtype.val : L_curr → ι₀) *
            (inclMat (Subtype.val : L_curr → ι₀))ᴴ) -
            inclMat (Subtype.val : L_curr → ι₀) * A *
              (inclMat (Subtype.val : L_curr → ι₀))ᴴ := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rwa [heq] at hconj
    exact h1.trans (smul_le_smul_of_nonneg_left
      (inclMat_mul_conjTranspose_le_one Subtype.val Subtype.val_injective) hR)
  unfold compressJ S45.restrict
  rw [← inclMat_block (Subtype.val : I → ι₀) (S45.pad L_curr A)]
  rw [Matrix.le_iff] at hpad ⊢
  have hconj := hpad.conjTranspose_mul_mul_same (inclMat (Subtype.val : I → ι₀))
  have heq : (inclMat (Subtype.val : I → ι₀))ᴴ *
      (R • (1 : S45.CMat ι₀) - S45.pad L_curr A) *
      inclMat (Subtype.val : I → ι₀) =
      R • (1 : S45.CMat I) -
        (inclMat (Subtype.val : I → ι₀))ᴴ * S45.pad L_curr A *
          inclMat (Subtype.val : I → ι₀) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      inclMat_conj_mul Subtype.val Subtype.val_injective]
  rwa [heq] at hconj

theorem submatrix_mul_conjTranspose_le {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : κ → ι) (hf : Function.Injective f) (M : Matrix ι ι ℂ) :
    (M.submatrix f f) * (M.submatrix f f)ᴴ ≤ (M * Mᴴ).submatrix f f := by
  rw [← inclMat_block f M, ← inclMat_block f (M * Mᴴ), Matrix.le_iff]
  set E := inclMat f
  have hdiff : Eᴴ * (M * Mᴴ) * E - (Eᴴ * M * E) * (Eᴴ * M * E)ᴴ =
      (Mᴴ * E)ᴴ * (1 - E * Eᴴ) * (Mᴴ * E) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [hdiff]
  exact (Matrix.le_iff.mp (inclMat_mul_conjTranspose_le_one f hf)).conjTranspose_mul_mul_same (Mᴴ * E)

theorem compressJ_mul_conjTranspose_le (I : Finset ι₀) (L_curr : Finset ι₀) (A : S45.CMat L_curr) :
    (compressJ I L_curr A) * (compressJ I L_curr A)ᴴ ≤
      compressJ I L_curr (A * Aᴴ) := by
  have hpad : (S45.pad L_curr A) * (S45.pad L_curr A)ᴴ = S45.pad L_curr (A * Aᴴ) := by
    rw [pad_eq_inclMat_mul L_curr A, pad_eq_inclMat_mul L_curr (A * Aᴴ)]
    set E := inclMat (Subtype.val : L_curr → ι₀)
    have hEH : (E * A * Eᴴ)ᴴ = E * Aᴴ * Eᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hEH]
    calc (E * A * Eᴴ) * (E * Aᴴ * Eᴴ)
        = E * A * (Eᴴ * E) * Aᴴ * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = E * (A * Aᴴ) * Eᴴ := by
          rw [inclMat_conj_mul Subtype.val Subtype.val_injective, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  unfold compressJ S45.restrict
  rw [← hpad]
  exact submatrix_mul_conjTranspose_le Subtype.val Subtype.val_injective (S45.pad L_curr A)

theorem compressJ_conjTranspose_mul_le (I : Finset ι₀) (L_curr : Finset ι₀) (A : S45.CMat L_curr) :
    (compressJ I L_curr A)ᴴ * (compressJ I L_curr A) ≤
      compressJ I L_curr (Aᴴ * A) := by
  have hconj : (compressJ I L_curr A)ᴴ = compressJ I L_curr Aᴴ := by
    ext a b
    simp only [compressJ, S45.restrict, Matrix.conjTranspose_apply, Matrix.submatrix_apply, S45.pad]
    split_ifs <;> simp
  have h := compressJ_mul_conjTranspose_le I L_curr Aᴴ
  rw [Matrix.conjTranspose_conjTranspose, ← hconj, Matrix.conjTranspose_conjTranspose] at h
  exact h

theorem compressJ_smul_a2 (I : Finset ι₀) (L : Finset ι₀) (c : ℝ) (A : S45.CMat L) :
    compressJ I L (c • A) = c • compressJ I L A := by
  ext a b
  simp only [compressJ, S45.restrict, Matrix.submatrix_apply, S45.pad, Matrix.smul_apply]
  split_ifs <;> simp


end AndersonAC.Monitor
