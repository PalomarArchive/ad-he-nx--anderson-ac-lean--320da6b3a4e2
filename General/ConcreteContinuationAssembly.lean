module

public import General.ConcreteContinuationInstalled

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial form comparison for clearing. The retained fraction
multiplies the old nonlocal energy. The complementary fraction pays
for the square norm of the charge. -/
noncomputable section
namespace Anderson.Sweep
open AndersonAC AndersonAC.S78 AndersonAC.AgentS78

private theorem target_comparison {C C₀ CL cL θ Y Q L X W ε : ℝ} (hC : 0 < C)
    (hC₀ : 0 ≤ C₀) (hCL : 0 ≤ CL) (hcL : 0 < cL)
    (hθ : 0 < θ) (hθ' : θ ≤ 3/4) (hY : 0 ≤ Y) (hL : 0 ≤ L)
    (hQ : Y/C^2 ≤ Q) (hQ' : Q ≤ C^2 * Y)
    (hX : cL*L ≤ X) (hX' : X ≤ C₀*Y + CL*L)
    (hε : ε ≤ 1/2)
    (hW : (1-ε)*(θ*X + (1-θ)*Q) ≤ W)
    (hW' : W ≤ (1+ε)*(θ*X + (1-θ)*Q)) :
    min (1/(4*C^2)) cL / 2 * (Y + θ*L) ≤ W ∧
    W ≤ 2 * max (C₀ + C^2) CL * (Y + θ*L) := by
  let m := min (1/(4*C^2)) cL
  let M := max (C₀ + C^2) CL
  have hm : 0 < m := lt_min (by positivity) hcL
  have hM : C₀ + C^2 ≤ M := le_max_left _ _
  have hx := (mul_nonneg hcL.le hL).trans hX
  have hq : 0 ≤ Q := le_trans (by positivity) hQ
  have ht := add_nonneg (mul_nonneg hθ.le hx)
    (mul_nonneg (by linarith : 0 ≤ 1-θ) hq)
  have hl : m * (Y + θ*L) ≤ θ*X + (1-θ)*Q := by
    have hu : m*Y ≤ (1-θ)*Q := by
      calc
        _ ≤ 1/(4*C^2) * Y := mul_le_mul_of_nonneg_right (min_le_left _ _) hY
        _ = 1/4 * (Y/C^2) := by ring
        _ ≤ (1-θ)*Q := mul_le_mul (by linarith) hQ (by positivity) (by linarith)
    have hv : m*(θ*L) ≤ θ*X := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_right _ _) hL).trans hX) hθ.le
    linarith
  have hu : θ*X + (1-θ)*Q ≤ M*(Y + θ*L) := by
    have h₁ := mul_le_mul_of_nonneg_left hX' hθ.le
    have h₂ := mul_le_mul_of_nonneg_right hM hY
    have h₃ := mul_le_mul_of_nonneg_right (show CL ≤ M from le_max_right _ _) (mul_nonneg hθ.le hL)
    have h₄ := mul_le_of_le_one_left (mul_nonneg hC₀ hY) (by linarith : θ ≤ 1)
    have h₅ := mul_le_of_le_one_left hq (by linarith : 1-θ ≤ 1)
    linarith
  constructor
  · refine le_trans ?_ hW
    change m / 2 * _ ≤ _
    linarith [mul_le_mul_of_nonneg_right hε ht]
  · refine hW'.trans ?_
    change _ ≤ 2*M*_
    linarith [mul_le_mul_of_nonneg_right hε ht]

private theorem weighted_square {y p C : ℝ} (hc : 0 < C) (h : 1/C ≤ p) (h' : p ≤ C) :
    y^2/C^2 ≤ y^2/p^2 ∧ y^2/p^2 ≤ C^2*y^2 := by
  have hp := (one_div_pos.mpr hc).trans_le h
  refine ⟨div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hp)
    (pow_le_pow_left₀ hp.le h' _),?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hp)]
  have hs := one_le_pow₀ ((div_le_iff₀ hc).mp h) (n:=2)
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg y)]

variable {d m n₀ j : ℕ} {u cP CP cL CL C₀ C t' θ : ℝ}
  {old sw : Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem Installed.assembly_comparison (h : Installed C (stageScale u j m) t' old sw r)
    (hm : 0 < m) (hu : u ∈ Set.Ioc (1/4:ℝ) 1) (hC : 1 ≤ C) (hCP : CP ≤ C) (hcp : 1/C ≤ cP)
    (hcL : 0 < cL) (hCL : 0 ≤ CL) (hC₀ : 0 < C₀)
    (hb : InitialBounds d m n₀ j u cP CP cL CL C₀ old r)
    (hθ : 0 < θ) (hθ' : θ ≤ 3/4) (he : θ*stageScale u j m = t')
    (hε : 2 * stageScale u j m ^ (0.10 * S78.delta) ≤ 1/2) :
    ∀ f, (2 * max (C₀ + C^2) CL)⁻¹ *
        spatialEnergy (nnGraph d m) sw.active (stageScale u n₀ m * t') f ≤ endpointEnergy sw r t' f ∧
      endpointEnergy sw r t' f ≤ (min (1/(4*C^2)) cL / 2)⁻¹ *
        spatialEnergy (nnGraph d m) sw.active (stageScale u n₀ m * t') f := by
  set t := stageScale u j m
  have ht : 0 < t := stageScale_pos' hu _ _
  have ht' := (mul_pos hθ ht).trans_eq he
  have hc := zero_lt_one.trans_le hC
  obtain ⟨hdiag,_,_,_,hsize,_,hcomp⟩ := hb
  have hne : sw.active.Nonempty := by
    rw [h.active]
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hsize))
  have hp : ∀ i ∈ sw.active, 0 ≤ (r i).im := by
    rw [h.active]
    exact fun i hi => (one_div_pos.mpr hc).le.trans (hcp.trans (hdiag i hi).2.1)
  have h₀ := stageScale_pos' hu n₀ m
  have hmax : 0 < max (C₀+C^2) CL := lt_max_of_lt_left (by positivity)
  have hmin : 0 < min (1/(4*C^2)) cL := lt_min (by positivity) hcL
  refine initial_comparison hm sw r t' ht' h.damped hne hp h.constant _ _ _
    (mul_pos h₀ ht') (half_pos hmin) (by positivity) ?_
  intro y hy
  have hy' : neutral old.active y := h.active ▸ hy
  obtain ⟨hl,hu',_⟩ := hcomp y hy'
  obtain ⟨ha,hb'⟩ := h.affine y hy'
  let Q := ∑ i ∈ old.active, y i ^ 2 / (r i).im ^ 2
  let Y := ∑ i ∈ old.active, y i ^ 2
  let L := (stageScale u n₀ m * t) * Data.lattice d m y
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : 0 ≤ L := mul_nonneg (mul_pos h₀ ht).le (Data.lattice_nonneg _)
  have hq (i) (hi : i ∈ old.active) := weighted_square (y:=y i) hc
    (hcp.trans (hdiag i hi).2.1) ((hdiag i hi).2.2.1.trans hCP)
  have hQ : Y/C^2 ≤ Q := by
    unfold Y Q
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (hq i hi).1
  have hQ' : Q ≤ C^2 * Y := by
    unfold Y Q
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (hq i hi).2
  have htgt : stageTarget old r t t' old.active y = θ*Xof old r t y + (1-θ)*Q := by
    unfold stageTarget
    rw [(div_eq_iff ht.ne').mpr he.symm]
  rw [htgt] at ha hb'
  have hX : cL*L ≤ Xof old r t y := by unfold L; rw [← mul_assoc]; exact hl
  have hX' : Xof old r t y ≤ C₀*Y + CL*L := by
    unfold L
    rw [← mul_assoc CL]
    exact hu'
  have heq : (∑ i ∈ sw.active, y i^2) + stageScale u n₀ m * t' *
      inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y = Y + θ*L := by
    rw [h.active,← he]
    unfold L Y Data.lattice
    ring
  rw [heq]
  exact target_comparison hc hC₀.le hCL hcL hθ hθ' hY hL hQ hQ' hX hX' hε ha hb'

end Anderson.Sweep
