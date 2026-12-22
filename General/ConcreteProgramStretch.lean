module

public import General.ConcreteProgramModes
public import AndersonAC.AgentS6Budget.UnionSmall
public import AndersonAC.AgentS6Budget.ExteriorSmall

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Polynomial prefactors and reciprocals of concentration rates can
both carry powers of logarithms. We use the midpoint of the two tail
exponents to absorb the latter loss. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open Filter Topology MeasureTheory AndersonAC AndersonAC.S6 AndersonAC.AgentS6
open AndersonAC.AgentS6Budget
set_option maxHeartbeats 1500000

namespace Slow
variable {f g : ℝ → ℝ}

theorem inv_min (hf : Slow (fun t => (f t)⁻¹)) (hg : Slow (fun t => (g t)⁻¹))
    (hf0 : ∀ t, 0 < f t) (hg0 : ∀ t, 0 < g t) :
    Slow (fun t => (min (f t) (g t))⁻¹) := by
  have he (t : ℝ) : (min (f t) (g t))⁻¹ = Max.max (f t)⁻¹ (g t)⁻¹ := by
    rcases le_total (f t) (g t) with h|h
    · rw [min_eq_left h,max_eq_left ((inv_le_inv₀ (hg0 _) (hf0 _)).mpr h)]
    · rw [min_eq_right h,max_eq_right ((inv_le_inv₀ (hf0 _) (hg0 _)).mpr h)]
  simp_rw [he]
  exact hf.max hg

theorem poly (hf : Slow f) (hg : Slow (fun t => (g t)⁻¹))
    (hg0 : ∀ t, 0 < g t)
    (p : ℝ) {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    f t * t^(-p) * Real.exp (-(g t) * t^(-a)) ≤ 1/3 * Real.exp (-(t^(-b))) := by
  let m := (a+b)/2
  have hm : b < m := by unfold m; linarith
  have hm' : -a < -m := by unfold m; linarith
  filter_upwards [self_mem_nhdsWithin,
    hf.spend (show -(p+1) < -p by linarith),hg.spend hm',
    poly_stretched_small 1 (p+1) 1 m b zero_lt_one hb hm] with t ht h₁ h₂ h₃
  change 0 < t at ht
  simp only [one_mul,neg_mul] at h₃
  have hh : t ^ (-m) ≤ g t * t^(-a) := (inv_mul_le_iff₀ (hg0 t)).mp h₂
  refine le_trans (mul_le_mul h₁ ?_ (Real.exp_pos _).le (by positivity)) h₃
  rw [neg_mul]
  exact Real.exp_le_exp.mpr (neg_le_neg hh)

end Slow

namespace Adaptive
theorem union_small {L b : ℝ → ℝ} (d : ℕ) (hd : 3 ≤ d) (Cloc : ℝ)
    (hCloc : 0 ≤ Cloc) (hL : ∀ t, 1 ≤ L t) (hb : ∀ t, 0 < b t)
    (hs : Slow L) (hb' : Slow (fun t => (b t)⁻¹)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : ℝ, 0 ≤ q →
      q ≤ L t * 5 ^ d * t ^ (-(d:ℝ) * (Cloc + 5)) →
      (8*q^2 + 2*q + 2) * Real.exp (-(b t) * t ^ (-budgetConcentrationExponent)) ≤
        1/3 * Real.exp (-(t ^ (-clearingExponent d))) := by
  let p := (d:ℝ)*(Cloc + 5)
  let A := fun t => L t * 5 ^ d
  have hp : 0 ≤ p := by unfold p; positivity
  have hA (t) : 1 ≤ A t := one_le_mul_of_one_le_of_one_le (hL t) (one_le_pow₀ (by norm_num))
  have hslow : Slow (fun t => 12 * (A t)^2) :=
    (Slow.const 12).mul ((hs.mul (Slow.const _)).pow 2)
  have he := hslow.poly hb' hb (2*p) (clearingExponent_pos d hd)
    (clearingExponent_lt_budgetConcentrationExponent d hd)
  filter_upwards [he,Ioo_mem_nhdsGT zero_lt_one] with t ht h
  intro q hq hq'
  have hu : 1 ≤ t^(-p) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.1 h.2.le (neg_nonpos.mpr hp)
  have hq'' : q ≤ A t * t ^ (-p) := by simpa [A,p] using hq'
  have hh := compressed_prefactor_le hq (one_le_mul_of_one_le_of_one_le (hA t) hu) hq''
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [mul_pow,← mul_assoc,← Real.rpow_natCast (t ^ (-p)) 2, ← Real.rpow_mul h.1.le]
  push_cast
  rwa [show -p * 2 = -(2*p) by ring]

theorem exterior_small {K L W : ℝ → ℝ} (d : ℕ) (Cf cf : ℝ) (hCf : 0 ≤ Cf) (hcf : 0 < cf)
    (hK : Slow K) (hL : Slow L) (hW : Slow W)
    (hl : ∀ t, 0 ≤ L t) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (heatLimit t : ℝ) * L t * Real.sqrt
        (2 * (Cf * (K t)^3 / t * t ^ (-(d : ℝ)) * Real.exp (-cf * t ^ (-4 : ℤ))) * W t) ≤
          Real.sqrt t * entryBudget t / 2 := by
  have hs := ((hL.pow 2).mul (hK.pow 3)).mul hW
  filter_upwards [self_mem_nhdsWithin,hs.spend (show -((d+1:ℕ):ℝ) < -(d:ℝ) by push_cast; linarith),
    exterior_numeric_small (d+1) 1 1 1 Cf cf zero_le_one zero_le_one zero_le_one hCf hcf]
    with t ht hb he
  change 0 < t at ht
  simp only [one_pow,mul_one] at he
  rw [mul_assoc, ← Real.sqrt_sq (hl t), ← Real.sqrt_mul (sq_nonneg _)]
  refine le_trans ?_ he
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.sqrt_le_sqrt
  have h := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2 * (Cf / t) * Real.exp (-cf * t ^ (-4 : ℤ)) by positivity)
  convert h using 1 <;> ring

end Adaptive
end Anderson.Scheduling.Schedule.Replay
