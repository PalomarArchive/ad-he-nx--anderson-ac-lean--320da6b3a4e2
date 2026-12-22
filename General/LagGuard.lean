module

public import General.LagGrowth
public import General.LapGrowth

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The inverse perturbation tests cost at most ten powers of the
logarithm, including the two powers from the row norm of the inverse. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open Anderson.LogLoss LagFinal Filter Topology Set S45

theorem shrink_polynomial {B : ℝ} (f : ℝ → ℝ)
    (h : ∀ u, 1 ≤ u → Growth u 4 (f u) B) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      logFactor t^2 * Real.sqrt t * f (logFactor t^2) < 1 := by
  filter_upwards [bound_eventually,
    (absorb B 10 (show (0:ℝ) < 1/2 by norm_num)).eventually
      (gt_mem_nhds zero_lt_one)] with t hb he
  change B * logFactor t ^ 10 * t ^ ((1:ℝ)/2) < 1 at he
  rw [← Real.sqrt_eq_rpow] at he
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (h _ (one_le_pow₀ hb.1)).bound (by positivity)) ?_
  convert he using 1
  ring

theorem eventual_guard {C A G : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hg : 0 ≤ G) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, lagGuard C A (G * logFactor t^2) t := by
  have h₁ := shrink_polynomial (B := 4 * C^2 * contractConst G A + 1)
    (fun u => 4 * C^2 * contractConst (G*u) A + 1) (fun u hu => by
      have h := (Growth.fixed u (by positivity : 0 ≤ 4*C^2)).times
        (contract_growth ha hg hu) hu
      exact h.plus (Growth.fixed u zero_le_one) hu)
  have h₂ := shrink_polynomial (B := (C * perturbCost A G + 1)^2)
    (fun u => (C * perturbCost A (G*u) + 1)^2) (fun u hu => by
      have h := (Growth.fixed u hc).times (perturb_growth ha hg hu) hu
      exact (h.plus (Growth.fixed u zero_le_one) hu).power 2)
  filter_upwards [bound_eventually,h₁,h₂] with t hb h1 h2
  have hg' : 0 ≤ G * logFactor t ^ 2 := by positivity
  have cc := (contract_growth ha hg (one_le_pow₀ (n := 2) hb.1)).left
  have pp := (perturb_growth ha hg (one_le_pow₀ (n := 2) hb.1)).left
  unfold lagGuard
  refine lt_min ((lt_div_iff₀ (by positivity)).mpr h1) ?_
  rw [div_pow,one_pow]
  exact (lt_div_iff₀ (by positivity)).mpr h2

theorem eventual_scales {C A K : ℝ} (hc : 1 ≤ C) (ha : 0 < A) (hk : 1 ≤ K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ K * logFactor t^2 ∧
      Real.sqrt t * (K * logFactor t^2) < (4*(2*C+A)^2)⁻¹ ∧
      t < 1 / (2 * (A^2 + 1)) ∧ lapSmall C * power t S45.beta ≤ 1 / (4*C) ∧
      lagGuard C A (envelope C A * (K * logFactor t^2)) t := by
  have hc' : 0 < C := one_pos.trans_le hc
  have hg : 0 ≤ envelope C A * K := by unfold envelope; positivity
  filter_upwards [bound_eventually,eventual_guard hc'.le ha.le hg,
    (absorb K 2 (show (0:ℝ) < 1/2 by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < (4*(2*C+A)^2)⁻¹ by positivity)),
    (gt_mem_nhds (show (0:ℝ) < 1 / (2*(A^2+1)) by positivity)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),
    (absorb (lapSmall C) 0 (show 0 < S45.beta by norm_num [S45.beta,delta])).eventually
      (ge_mem_nhds (show (0:ℝ) < 1/(4*C) by positivity))] with t hb hl hs ht hp
  refine ⟨one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hb.1),?_,ht,?_,?_⟩
  · rw [mul_comm,Real.sqrt_eq_rpow]
    exact hs
  · change lapSmall C * logFactor t ^ 0 * t ^ S45.beta ≤ _ at hp
    rw [pow_zero,mul_one] at hp
    exact hp
  · rwa [← mul_assoc]

end AndersonAC.AgentS45.Logarithmic
