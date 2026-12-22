module

public import General.FormInputs
public import AndersonAC.AgentS78.FormJoin
public import AndersonAC.S3.ChargeEstimate
public import AndersonAC.S3Circ.Circulant

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The single-port initial Fourier estimate. Adapted from Yao Xu,
AgentS78.Construction.TileStartFourier (Apache-2.0). -/
noncomputable section
namespace Anderson.Sweep.Data
open AndersonAC AgentS78 OAI.Anderson

theorem single_charge {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (m : ℕ), 0 < m →
      ∀ y : Torus d m → ℝ,
      S3.form (S3.laplacianPlus (d := d) (L := sideLength m)) (cx y) ≤
        C * S45.power (S45.l1 y) (4 / 3) * S45.power (S45.l2sq y) (1 / 3) := by
  obtain ⟨C,hC,hF⟩ := S3.fourier_charge_of S3.circulantCalculus_proof hd
  refine ⟨C,hC,fun m hm y => ?_⟩
  have hL : 4 ≤ sideLength m := by
    unfold sideLength
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (20 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf (i : S3.Torus d (sideLength m)) : (Finset.univ.filter (fun x => id x = i)) = {i} := by
    ext x; simp
  have hi : S3.atMostTwo (d := d) (L := sideLength m) id := by
    intro i
    rw [hf, Finset.card_singleton]; decide
  have hs : S3.siteSum (d := d) (L := sideLength m) id (cx y) = cx y := by
    ext x
    unfold S3.siteSum
    rw [hf, Finset.sum_singleton]
  have h := hF (sideLength m) hL (Torus d m) id hi (cx y)
  have h1 : S3.normOne (cx y) = S45.l1 y := by
    unfold S3.normOne S45.l1 cx
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real]
  have h2 : S3.normSq (cx y) = S45.l2sq y := by
    unfold S3.normSq S45.l2sq cx
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_real]
  rw [hs,h1,h2] at h
  have h3 : Real.rpow (Real.sqrt (S45.l2sq y)) (2 / 3) = S45.power (S45.l2sq y) (1 / 3) := by
    have h0 : 0 ≤ S45.l2sq y := Finset.sum_nonneg fun _ _ => by positivity
    unfold S45.power
    rw [Real.sqrt_eq_rpow]
    change (S45.l2sq y ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) = S45.l2sq y ^ (1 / 3 : ℝ)
    rw [← Real.rpow_mul h0]; norm_num
  rw [h3] at h
  exact h

end Anderson.Sweep.Data
