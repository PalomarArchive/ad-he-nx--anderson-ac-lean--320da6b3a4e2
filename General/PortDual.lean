module

public import General.RestrictionEnergy
public import General.FormInputs

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The transpose bound follows from the ambient energy of the extension
and the starting sharp inverse-form estimate. Its constant can be fixed
before the surviving set is known. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem from_extension {M : RMat I} (B : Matrix I J ℝ) (hM : constantKernel M)
    {K : ℝ} (hk : 0 < K) (hb : ∀ w, qform M (B *ᵥ w) ≤ K * l2sq w)
    (y : I → ℝ) (hy : neutral y) :
    l2sq (Bᵀ *ᵥ y) ≤ K * dualForm (qform M) y := by
  let w := Bᵀ *ᵥ y
  have he : dotProduct y (B *ᵥ w) = l2sq w := by
    rw [dotProduct_mulVec]
    have hv : y ᵥ* B = w := by ext i; simp [w,vecMul,mulVec,dotProduct,mul_comm]
    rw [hv]
    simp [dotProduct,l2sq,Real.norm_eq_abs,pow_two]
  have h := Monitor.test_le_sup hM hy (K⁻¹ • (B *ᵥ w))
  rw [dotProduct_smul,smul_eq_mul,he,Monitor.qform_scale] at h
  have ha := mul_le_mul_of_nonneg_left (hb w) (sq_nonneg K⁻¹)
  have hc : K⁻¹ * l2sq w ≤ dualForm (qform M) y := by
    calc
      _ = 2 * (K⁻¹ * l2sq w) - K⁻¹ ^ 2 * (K * l2sq w) := by field_simp <;> ring
      _ ≤ _ := (sub_le_sub_left ha _).trans h
  exact (inv_mul_le_iff₀ hk).mp hc

theorem submatrix_load (B : Matrix I J ℝ) (L : Finset I) (y : L → ℝ) :
    (B.submatrix (Subtype.val : L → I) id)ᵀ *ᵥ y = Bᵀ *ᵥ zeroLoad L y := by
  ext j
  exact (load_sum L y (fun i a => B i j * a) (fun i => mul_zero _)).symm

theorem Data.Initial.dual_coarse {d m : ℕ} {D : Data (OAI.Anderson.Torus d m)}
    {A : ℝ} (h : D.Initial A (Data.lattice d m) (Data.coarse d m D.t))
    (hA : 1 ≤ A) (ht : D.t ≤ 1) (y : OAI.Anderson.Torus d m → ℝ) (hy : neutral y) :
    D.initialState.X D.t y ≤ 2*A^2 * Data.coarse d m D.t y := by
  have hp : 0 < A := zero_lt_one.trans_le hA
  have he : power D.t kappa ≤ 1 := Real.rpow_le_one D.ht.le ht
    (by norm_num [kappa,S45.delta])
  have hw : (∑ i, y i ^ 2 / (D.r i).im ^ 2) ≤ A^2 * l2sq y := by
    unfold l2sq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : 0 < (D.r i).im := lt_of_lt_of_le (by positivity) (h.broad i).2
    have hu := (div_le_iff₀ hp).mp (h.broad i).2
    rw [Real.norm_eq_abs,sq_abs,div_le_iff₀ (by positivity)]
    calc
      _ = y i ^ 2 * 1 := by ring
      _ ≤ y i ^ 2 * ((D.r i).im * A)^2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hu) (sq_nonneg _)
      _ = _ := by ring
  have hz : 0 ≤ l2sq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx := mul_le_mul (show 1 + power D.t kappa ≤ 2 by linarith) hw
    (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have hl := mul_le_mul_of_nonneg_right (show A ≤ 2*A^2 by nlinarith)
    (mul_nonneg D.ht.le (Data.lattice_nonneg y))
  unfold Data.coarse
  exact (h.sharp y hy).trans (by linarith)

end Anderson.Sweep
