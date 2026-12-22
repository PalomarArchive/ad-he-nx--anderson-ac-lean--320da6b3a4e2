module

public import General.MonitorPadding
public import General.MomentTransfer

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Portions adapted from Yao Xu, anderson-ac-lean4, Apache 2.0.
   The numerical monitor estimates apply to variable moments and no binary sampler. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem posSemidef_fromBlocks_diag_a2 {P H : Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H] (A : S45.CMat P) (D : S45.CMat H)
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D : Matrix (P ⊕ H) (P ⊕ H) ℂ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.fromBlocks hA.1 (by simp) hD.1, ?_⟩
  intro x
  have hsplit : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    rw [Matrix.fromBlocks_mulVec]
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  rw [hsplit]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

theorem fromBlocks_le_smul_one {P H : Type*} [Fintype P] [DecidableEq P]
    [Fintype H] [DecidableEq H] {M1 : S45.CMat P} {M2 : S45.CMat H} {R : ℝ}
    (h1 : M1 ≤ R • (1 : S45.CMat P)) (h2 : M2 ≤ R • (1 : S45.CMat H)) :
    Matrix.fromBlocks M1 0 0 M2 ≤ R • (1 : S45.CMat (P ⊕ H)) := by
  rw [Matrix.le_iff] at h1 h2 ⊢
  have heq : R • (1 : S45.CMat (P ⊕ H)) - Matrix.fromBlocks M1 0 0 M2 =
      Matrix.fromBlocks (R • (1 : S45.CMat P) - M1) 0 0 (R • (1 : S45.CMat H) - M2) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.one_apply]
  rw [heq]
  exact posSemidef_fromBlocks_diag_a2 _ _ h1 h2

theorem scalarDilation_sq (u : ℂ) :
    (scalarDilation u) ^ 2 = (‖u‖ ^ 2) • (1 : S45.CMat (Fin 2)) := by
  have hnorm : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm' : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm]; exact hnorm
  have hone : (‖u‖ ^ 2) • (1 : S45.CMat (Fin 2)) =
      !![((‖u‖ ^ 2 : ℝ) : ℂ), 0; 0, ((‖u‖ ^ 2 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, Complex.real_smul]
  rw [hone, pow_two, scalarDilation, Matrix.mul_fin_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add, hnorm, hnorm']

theorem scalarDilation_norm_le (u : ℂ) : ‖scalarDilation u‖ ≤ ‖u‖ := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (scalarDilation u)
  rw [(scalarDilation_isHermitian u).eq, ← sq, scalarDilation_sq u, norm_smul,
    Real.norm_of_nonneg (sq_nonneg ‖u‖)] at h1
  have h_one : ‖(1 : S45.CMat (Fin 2))‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hsq : ‖scalarDilation u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    calc ‖scalarDilation u‖ ^ 2 = ‖scalarDilation u‖ * ‖scalarDilation u‖ := sq _
      _ = ‖u‖ ^ 2 * ‖(1 : S45.CMat (Fin 2))‖ := h1.symm
      _ ≤ ‖u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left h_one (sq_nonneg _)
      _ = ‖u‖ ^ 2 := mul_one _
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u) (by linarith)

theorem scalarBlock_sq_eq (a : ℝ) :
    (scalarBlock a) ^ 2 = scalarBlock (a ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, scalarBlock, Matrix.mul_apply, Fin.sum_univ_two]

theorem scalarBlock_sq_le (a : ℝ) :
    (scalarBlock a) ^ 2 ≤ (|a| ^ 2) • (1 : S45.CMat (Fin 2)) := by
  rw [Matrix.le_iff]
  let B : S45.CMat (Fin 2) := !![0, 0; 0, (a : ℂ)]
  have heq : (|a| ^ 2) • (1 : S45.CMat (Fin 2)) - (scalarBlock a) ^ 2 = Bᴴ * B := by
    rw [sq_abs, pow_two (scalarBlock a), scalarBlock, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.real_smul, Matrix.one_apply, sq]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self B

theorem scalarBlock_norm_le (a : ℝ) : ‖scalarBlock a‖ ≤ |a| := by
  have hdiag : scalarBlock a = Matrix.diagonal ![(a : ℂ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarBlock]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg a)).mpr fun i => ?_
  fin_cases i <;> simp

theorem padInto_smul_a2 {α : Type} [Fintype α] [DecidableEq α] (D : ℕ) (e : α → Fin D)
    (c : ℝ) (A : S45.CMat α) : padInto D e (c • A) = c • padInto D e A := by
  ext a b
  simp only [padInto, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem scalarDilation_add_a2 (u w : ℂ) :
    scalarDilation (u + w) = scalarDilation u + scalarDilation w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarDilation]

theorem scalarDilation_smul_a2 (c : ℝ) (u : ℂ) :
    scalarDilation (c • u) = c • scalarDilation u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarDilation, Complex.real_smul]

theorem scalarBlock_add_a2 (a b : ℝ) : scalarBlock (a + b) = scalarBlock a + scalarBlock b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarBlock]

theorem scalarBlock_smul_a2 (c a : ℝ) : scalarBlock (c • a) = c • scalarBlock a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarBlock, Complex.real_smul]

theorem dilation_smul_a2 {P H : Type*} (c : ℝ) (B : Matrix P H ℂ) :
    S45.dilation (c • B) = c • S45.dilation B := by
  simp [S45.dilation, Matrix.fromBlocks_smul, Matrix.conjTranspose_smul]

theorem map_ofReal_add_a2 {H : Type*} (X Y : S45.RMat H) :
    (X + Y).map (fun a : ℝ => (a : ℂ)) =
      X.map (fun a : ℝ => (a : ℂ)) + Y.map (fun a : ℝ => (a : ℂ)) := by
  ext a b
  simp

theorem map_ofReal_smul_a2 {H : Type*} (c : ℝ) (X : S45.RMat H) :
    (c • X).map (fun a : ℝ => (a : ℂ)) = c • X.map (fun a : ℝ => (a : ℂ)) := by
  ext a b
  simp [Complex.real_smul]

/-- Lag monitor map `c ↦ pad(scalarDilation c)`. -/
def ΦS_a2 (D : ℕ) (e : Fin 2 → Fin D) : ℂ →L[ℝ] S45.CMat (Fin D) :=
  clmOf_a2 (fun c => padInto D e (scalarDilation c))
    (fun a b => by rw [scalarDilation_add_a2, padInto_add])
    (fun c a => by rw [scalarDilation_smul_a2, padInto_smul_a2])

/-- Row monitor map `a ↦ pad(scalarBlock a)`. -/
def ΦR_a2 (D : ℕ) (e : Fin 2 → Fin D) : ℝ →L[ℝ] S45.CMat (Fin D) :=
  clmOf_a2 (fun a => padInto D e (scalarBlock a))
    (fun a b => by rw [scalarBlock_add_a2, padInto_add])
    (fun c a => by rw [scalarBlock_smul_a2, padInto_smul_a2])

/-- `J` monitor map `A ↦ pad(dilation(compress A))`. -/
theorem ΦS_norm_le (D : ℕ) (e : Fin 2 → Fin D) (he : Function.Injective e) (c : ℂ) :
    ‖ΦS_a2 D e c‖ ≤ ‖c‖ := by
  change ‖padInto D e (scalarDilation c)‖ ≤ ‖c‖
  rw [padInto_norm D e he]
  exact scalarDilation_norm_le c

theorem ΦR_norm_le (D : ℕ) (e : Fin 2 → Fin D) (he : Function.Injective e) (a : ℝ) :
    ‖ΦR_a2 D e a‖ ≤ ‖a‖ := by
  change ‖padInto D e (scalarBlock a)‖ ≤ ‖a‖
  rw [padInto_norm D e he, Real.norm_eq_abs]
  exact scalarBlock_norm_le a

theorem zero_le_one_cmat_a2 {ι : Type*} [Fintype ι] [DecidableEq ι] : (0 : S45.CMat ι) ≤ 1 := by
  rw [Matrix.nonneg_iff_posSemidef]
  exact Matrix.PosSemidef.one

theorem sum_fromBlocks_a2 {ι P H : Type*} [Fintype P] [Fintype H] (S : Finset ι)
    (a : ι → S45.CMat P) (b : ι → S45.CMat H) :
    ∑ v ∈ S, Matrix.fromBlocks (a v) 0 0 (b v) =
      Matrix.fromBlocks (∑ v ∈ S, a v) 0 0 (∑ v ∈ S, b v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Matrix.fromBlocks_zero]
  | insert v S hv ih =>
    rw [Finset.sum_insert hv, Finset.sum_insert hv, Finset.sum_insert hv, ih,
      Matrix.fromBlocks_add]
    simp

/-- Stack bound for scalar monitors. -/
theorem stack_scalar_a2 {ι : Type} (S : Finset ι) (D : ℕ) (e : Fin 2 → Fin D)
    (he : Function.Injective e) (Mv : ι → S45.CMat (Fin 2)) (a : ι → ℝ)
    (hM : ∀ v ∈ S, (Mv v) ^ 2 ≤ a v • (1 : S45.CMat (Fin 2))) (R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∑ v ∈ S, a v ≤ R) :
    ∑ v ∈ S, (padInto D e (Mv v)) ^ 2 ≤ R • (1 : S45.CMat (Fin D)) := by
  have hsq : ∑ v ∈ S, (padInto D e (Mv v)) ^ 2 = padInto D e (∑ v ∈ S, (Mv v) ^ 2) := by
    rw [padInto_sum]
    exact Finset.sum_congr rfl fun v _ => padInto_sq D e he (Mv v)
  rw [hsq]
  refine padInto_le_smul_one D e he hR0 ?_
  refine (Finset.sum_le_sum hM).trans ?_
  rw [← Finset.sum_smul]
  exact smul_le_smul_of_nonneg_right hR zero_le_one_cmat_a2

/-- Stack bound for dilation monitors. -/
theorem stack_dil_a2 {ι P H : Type} [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H]
    (S : Finset ι) (D : ℕ) (e : P ⊕ H → Fin D) (he : Function.Injective e)
    (B : ι → Matrix P H ℂ) (R : ℝ) (hR0 : 0 ≤ R)
    (h1 : ∑ v ∈ S, B v * (B v)ᴴ ≤ R • (1 : S45.CMat P))
    (h2 : ∑ v ∈ S, (B v)ᴴ * B v ≤ R • (1 : S45.CMat H)) :
    ∑ v ∈ S, (padInto D e (S45.dilation (B v))) ^ 2 ≤ R • (1 : S45.CMat (Fin D)) := by
  have hsq : ∑ v ∈ S, (padInto D e (S45.dilation (B v))) ^ 2 =
      padInto D e (Matrix.fromBlocks (∑ v ∈ S, B v * (B v)ᴴ) 0 0 (∑ v ∈ S, (B v)ᴴ * B v)) := by
    rw [← sum_fromBlocks_a2, padInto_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [padInto_sq D e he, (AgentS45.dilation_square_proof (B v)).2.1]
  rw [hsq]
  exact padInto_le_smul_one D e he hR0 (fromBlocks_le_smul_one h1 h2)


end AndersonAC.Monitor
