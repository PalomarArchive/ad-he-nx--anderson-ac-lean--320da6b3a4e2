module

public import AndersonAC.S45.MatrixProbProof
public import AndersonAC.AgentS78.PadNorm

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Portions adapted from Yao Xu, anderson-ac-lean4, Apache 2.0.
   The numerical monitor estimates apply to variable moments and no binary sampler. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open AndersonAC.AgentS78
def padInto {α : Type} [Fintype α] [DecidableEq α] (D : ℕ) (e : α → Fin D) (A : S45.CMat α) :
    S45.CMat (Fin D) :=
  fun a b => ∑ x, ∑ y, if e x = a ∧ e y = b then A x y else 0

def scalarDilation (u : ℂ) : S45.CMat (Fin 2) := !![0, u; star u, 0]

/-- Real scalar as a `1 × 1` block in `Fin 2` (row proxies). -/
def scalarBlock (a : ℝ) : S45.CMat (Fin 2) := !![(a : ℂ), 0; 0, 0]
theorem padInto_submatrix {α : Type} [Fintype α] [DecidableEq α] (D : ℕ) (e : α → Fin D)
    (he : Function.Injective e) (A : S45.CMat α) : (padInto D e A).submatrix e e = A := by
  ext a b
  simp only [submatrix_apply, padInto]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro y _ hy; simp [he.eq_iff, hy]
  · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [he.eq_iff, hy]
  · simp

theorem dilation_norm {P H : Type*} [Fintype P] [Fintype H] [DecidableEq P] [DecidableEq H]
    (B : Matrix P H ℂ) : ‖S45.dilation B‖ = ‖B‖ :=
  (AndersonAC.AgentS45.dilation_square_proof B).2.2

theorem padInto_add {α : Type} [Fintype α] [DecidableEq α] (D : ℕ) (e : α → Fin D)
    (A B : S45.CMat α) : padInto D e (A + B) = padInto D e A + padInto D e B := by
  ext a b
  simp only [padInto, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem padInto_zero {α : Type} [Fintype α] [DecidableEq α] (D : ℕ) (e : α → Fin D) :
    padInto D e (0 : S45.CMat α) = 0 := by
  ext a b; simp [padInto]

theorem dilation_add {P H : Type*} (A B : Matrix P H ℂ) :
    S45.dilation (A + B) = S45.dilation A + S45.dilation B := by
  simp [S45.dilation, Matrix.fromBlocks_add, Matrix.conjTranspose_add]

theorem dilation_zero {P H : Type*} : S45.dilation (0 : Matrix P H ℂ) = 0 := by
  simp [S45.dilation]

theorem padInto_isHermitian {α : Type} [Fintype α] [DecidableEq α]
    (D : ℕ) (e : α → Fin D) (A : S45.CMat α) (hA : A.IsHermitian) :
    (padInto D e A).IsHermitian := by
  change Matrix.conjTranspose (padInto D e A) = padInto D e A
  ext a b
  simp only [Matrix.conjTranspose_apply, padInto, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h₁ : e x = a
  · by_cases h₂ : e y = b
    · simpa [h₁, h₂, and_comm] using hA.apply x y
    · simp [h₁, h₂, and_comm]
  · by_cases h₂ : e y = b <;> simp [h₁, h₂, and_comm]

theorem padInto_norm {α : Type} [Fintype α] [DecidableEq α]
    (D : ℕ) (e : α → Fin D) (he : Function.Injective e) (A : S45.CMat α) :
    ‖padInto D e A‖ = ‖A‖ := by
  have hsupp : ∀ a b, (∀ x, e x ≠ a) ∨ (∀ x, e x ≠ b) → padInto D e A a b = 0 := by
    intro a b h
    rcases h with h | h
    · simp [padInto, h]
    · simp [padInto, h]
  calc
    ‖padInto D e A‖ = ‖(padInto D e A).submatrix e e‖ :=
      (norm_submatrix_of_support e he (padInto D e A) hsupp).symm
    _ = ‖A‖ := by rw [padInto_submatrix D e he A]

theorem scalarDilation_isHermitian (u : ℂ) : (scalarDilation u).IsHermitian := by
  change Matrix.conjTranspose (scalarDilation u) = scalarDilation u
  ext a b
  fin_cases a <;> fin_cases b <;> simp [scalarDilation, Matrix.conjTranspose_apply]

theorem scalarBlock_isHermitian (a : ℝ) : (scalarBlock a).IsHermitian := by
  change Matrix.conjTranspose (scalarBlock a) = scalarBlock a
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarBlock, Matrix.conjTranspose_apply]

theorem padInto_eq_inclMat_mul {α : Type} [Fintype α] [DecidableEq α]
    (D : ℕ) (e : α → Fin D) (he : Function.Injective e) (A : S45.CMat α) :
    padInto D e A = inclMat e * A * (inclMat e)ᴴ := by
  have hsupp : ∀ a b, (∀ x, e x ≠ a) ∨ (∀ x, e x ≠ b) → padInto D e A a b = 0 := by
    intro a b h; rcases h with h | h <;> simp [padInto, h]
  have hpad := inclMat_pad e he (padInto D e A) hsupp
  rw [padInto_submatrix D e he A] at hpad
  exact hpad.symm

theorem padInto_sq {α : Type} [Fintype α] [DecidableEq α]
    (D : ℕ) (e : α → Fin D) (he : Function.Injective e) (A : S45.CMat α) :
    (padInto D e A) ^ 2 = padInto D e (A ^ 2) := by
  rw [sq, sq, padInto_eq_inclMat_mul D e he A, padInto_eq_inclMat_mul D e he (A * A)]
  calc (inclMat e * A * (inclMat e)ᴴ) * (inclMat e * A * (inclMat e)ᴴ)
      = inclMat e * A * ((inclMat e)ᴴ * inclMat e) * A * (inclMat e)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = inclMat e * (A * A) * (inclMat e)ᴴ := by
        rw [inclMat_conj_mul e he, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

theorem padInto_sum {α ι : Type} [Fintype α] [DecidableEq α]
    (D : ℕ) (e : α → Fin D) (s : Finset ι) (f : ι → S45.CMat α) :
    padInto D e (∑ i ∈ s, f i) = ∑ i ∈ s, padInto D e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padInto_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, padInto_add, ih]

theorem inclMat_mul_conjTranspose_le_one {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : κ → ι) (hf : Function.Injective f) :
    inclMat f * (inclMat f)ᴴ ≤ (1 : Matrix ι ι ℂ) := by
  rw [Matrix.le_iff]
  set P := inclMat f * (inclMat f)ᴴ
  have hPH : Pᴴ = P := by
    dsimp [P]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hP2 : P * P = P := by
    dsimp [P]
    calc (inclMat f * (inclMat f)ᴴ) * (inclMat f * (inclMat f)ᴴ)
        = inclMat f * ((inclMat f)ᴴ * inclMat f) * (inclMat f)ᴴ := by simp only [Matrix.mul_assoc]
      _ = P := by rw [inclMat_conj_mul f hf, Matrix.mul_one]
  have hproj : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP2]; abel
  rw [← hproj]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)

theorem padInto_le_smul_one {α : Type} [Fintype α] [DecidableEq α]
    (D : ℕ) (e : α → Fin D) (he : Function.Injective e)
    {A : S45.CMat α} {R : ℝ} (hR : 0 ≤ R) (hA : A ≤ R • (1 : S45.CMat α)) :
    padInto D e A ≤ R • (1 : S45.CMat (Fin D)) := by
  rw [padInto_eq_inclMat_mul D e he A]
  have h1 : inclMat e * A * (inclMat e)ᴴ ≤ R • (inclMat e * (inclMat e)ᴴ) := by
    rw [Matrix.le_iff] at hA ⊢
    have hconj := hA.conjTranspose_mul_mul_same (inclMat e)ᴴ
    have heq : ((inclMat e)ᴴ)ᴴ * (R • (1 : S45.CMat α) - A) * (inclMat e)ᴴ =
        R • (inclMat e * (inclMat e)ᴴ) - inclMat e * A * (inclMat e)ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rwa [heq] at hconj
  have h2 : R • (inclMat e * (inclMat e)ᴴ) ≤ R • (1 : S45.CMat (Fin D)) :=
    smul_le_smul_of_nonneg_left (inclMat_mul_conjTranspose_le_one e he) hR
  exact h1.trans h2


end AndersonAC.Monitor
