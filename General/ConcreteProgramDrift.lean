module

public import General.ConcreteProgramSlow
public import AndersonAC.L64.LeverageDrift

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale dependent form of the conditional leverage drift estimate.
Adapted from Yao Xu, AndersonAC/L64/LeverageDrift.lean (Apache-2.0).
The powers in the margin inequalities are unchanged. Uniformity for a
slow envelope follows from the explicit drift estimate and closure of
slow functions under the operations in KA and KP. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open Filter Topology MeasureTheory AndersonAC.L64
set_option maxHeartbeats 2400000

namespace Slow
variable {C : ℝ → ℝ} (h : Slow C) (c : ℝ)
include h

theorem k1 : Slow (fun t => K1c (C t)) :=
  ((h.pow 2).add (h.pow 3)).add ((const _).mul (h.pow 5))

theorem k2 : Slow (fun t => K2c (C t)) :=
  (h.add (h.pow 2)).add ((const _).mul (h.pow 4))

theorem kphi : Slow (fun t => KPhi (C t) c) := by
  have b := ((const 4).mul h).pow 2
  have x := (const 2).mul b
  exact (const 3).mul ((((x.add (const 1)).pow 2)).add (x.div (c^2)))

theorem kw : Slow (fun t => Kω (C t)) :=
  (const 2).mul ((const 1).add ((const 2).mul (((const 4).mul h).pow 2)))

theorem ka : Slow (fun t => KA (C t) c (C t + K1c (C t)) (K2c (C t))) := by
  have x := ((const 2).mul h.k2).add ((const 3).mul (h.div c))
  have y := ((const 6).mul (h.add h.k1)).div c
  have z := ((const 4).mul ((const 1).add ((const 2).mul h.kw))).mul (h.kphi c)
  exact (((const 3).mul x).add y).add z

theorem kp : Slow (fun t => KP (C t) c (C t + K1c (C t)) (K2c (C t))) := by
  have x := ((const 2).mul h.k2).add ((const 3).mul (h.div c))
  have y := h.add h.k1
  have b := (const 4).mul h
  have u := h.div c
  have z := h.kphi c
  have p := ((const 4).mul u).add ((const 2).mul x)
  have p := (p.add ((const 8).mul y)).add (((const 4).mul y).div c)
  have p := p.add ((((const 4).mul (b.pow 2)).mul u).mul z.sqrt)
  have p := p.add (((const 16).mul b).mul z.sqrt)
  have p := p.add (((const 16).mul h.kw).mul z)
  have p := p.add (((const 16).mul (b.pow 2)).mul u)
  have p := p.add (((const 4).mul (b.pow 4)).mul (u.pow 2))
  exact p.add ((((const 32).mul ((const 2).add ((const 4).mul (b.pow 2)))).mul h.kw).mul z)

theorem driftMargins {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      t ≤ 1 ∧ 4 * (C t)^2 * √t ≤ 1 ∧ t^κ ≤ 1/2 ∧
      3 * (C t / c) * t^κ ≤ 1 ∧ K2c (C t) * t^κ ≤ 1 ∧
      (t^κ)^2 * KPhi (C t) c ≤ 1/16 ∧
      KA (C t) c (C t + K1c (C t)) (K2c (C t)) * t^κ ≤ ε ∧
      KP (C t) c (C t + K1c (C t)) (K2c (C t)) * t^κ ≤ ε := by
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    ((const 4).mul (h.pow 2)).absorb (show (0:ℝ) < 1/2 by norm_num) zero_lt_one,
    (const 1).absorb hκ (show (0:ℝ) < 1/2 by norm_num),
    ((const 3).mul (h.div c)).absorb hκ zero_lt_one, h.k2.absorb hκ zero_lt_one,
    (h.kphi c).absorb (add_pos hκ hκ) (show (0:ℝ) < 1/16 by norm_num),
    (h.ka c).absorb hκ hε,(h.kp c).absorb hκ hε] with t ht hs hu hc h₂ hφ ha hp
  refine ⟨ht.2.le,?_,?_,hc,h₂,?_,ha,hp⟩
  · rwa [Real.sqrt_eq_rpow]
  · rwa [one_mul] at hu
  · rw [mul_comm,sq,← Real.rpow_add ht.1]
    exact hφ

end Slow

theorem leverage_drift_slow {C : ℝ → ℝ} (hslow : Slow C) {c δ ν e₀ βw : ℝ} (hc0 : 0 < c) (hν0 : 0 ≤ ν) (hν1 : ν < (1 + δ) / 2)
    (he0 : 0 < e₀) (he1 : e₀ < δ - ν) (hβ0 : e₀ / 2 < βw) (hβ1 : βw < 1 / 2) :
    ∀ ε > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t < t₀ →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (r : ι → ℂ) (B : Finset ι)
      (x : ι) (τ : ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ξ : Ω → ℝ) (η : ℝ),
    M.IsSymm →
    (∀ i, ‖(damped M t r)⁻¹ i i‖ + ‖r i‖ ≤ C t) →
    (∀ i, c ≤ (r i).im ∧ (r i).im ≤ C t) →
    (∀ i, ‖(damped M t r)⁻¹ i i - r i‖ ≤ C t * t ^ βw) →
    (∀ i, ∑ j, ‖((√t : ℝ) : ℂ) * (damped M t r)⁻¹ i j‖ ^ 4 ≤ t ^ (1 + δ)) →
    (B.card : ℝ) ≤ t ^ (-ν) → x ∉ B → 0 < τ →
    (∀ i ∈ Bᶜ, preLev M t r B τ i ≤ preLev M t r B τ x) →
    2 * t ^ (1 + e₀) ≤ preLev M t r B τ x → preLev M t r B τ x ≤ 4 * t ^ (1 + e₀) →
    Measurable ξ → ∫ ω, ξ ω ∂μ = 0 → ∫ ω, ξ ω ^ 2 ∂μ = t - η →
    (∀ᵐ ω ∂μ, |ξ ω| ≤ C t * √t) → 0 ≤ η / t → η / t ≤ C t * t →
    Integrable (fun ω => postA M t r B x τ (ξ ω) - preA M t r B τ) μ ∧
    Integrable (fun ω => postP M t r B x τ (ξ ω) - preP M t r B τ) μ ∧
    |∫ ω, (postA M t r B x τ (ξ ω) - preA M t r B τ) ∂μ| ≤ ε * preLev M t r B τ x ∧
    ∫ ω, (postP M t r B x τ (ξ ω) - preP M t r B τ) ∂μ ≤ -(1 - ε) * preLev M t r B τ x ^ 2 := by
  intro ε hε
  have hκ0 : 0 < κexp δ ν e₀ βw := by
    unfold κexp
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  have hκ1 : κexp δ ν e₀ βw ≤ βw - e₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κexp δ ν e₀ βw ≤ (δ - ν - e₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κexp δ ν e₀ βw ≤ e₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ4 : κexp δ ν e₀ βw ≤ (1 + δ) / 2 - ν := (min_le_right _ _).trans (min_le_right _ _)
  set κ := κexp δ ν e₀ βw
  obtain ⟨t₀, ht₀, hsub⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    (hslow.driftMargins c hκ0 hε)
  refine ⟨t₀,ht₀,?_⟩
  intro t ht htt₀ ι _ _ M r B x τ Ω _ μ _ ξ η hM hgr hp hlag hfour hB hx hτ hmax hmlo hmhi
    hξm hm1 hm2 hξb hη0 hη1
  obtain ⟨ht1,hs,hu1,huC,huK2,huΦ,hKA,hKP⟩ := hsub (show t ∈ Set.Ioo 0 t₀ from ⟨ht,htt₀⟩)
  set X := C t
  set KA' := KA X c (X + K1c X) (K2c X)
  set KP' := KP X c (X + K1c X) (K2c X)
  have hC : 0 ≤ X := hc0.le.trans ((hp x).1.trans (hp x).2)
  have hsmall : Small t X := ⟨ht, ht1, hC, hs⟩
  set u := t ^ κ with hu_def
  have hu0 : 0 < u := Real.rpow_pos_of_pos ht _
  -- exponent bookkeeping
  set m := preLev M t r B τ x with hm_def
  have hpos1 : 0 < t ^ (1 + e₀) := Real.rpow_pos_of_pos ht _
  have hm0 : 0 < m := by linarith
  have hθu : t ^ βw ≤ u := rpow_le_of_le ht ht1 (by linarith)
  have hsθ : √t ≤ t ^ βw := by
    rw [Real.sqrt_eq_rpow]; exact rpow_le_of_le ht ht1 (by linarith)
  have hu2 : u ^ 2 = t ^ (2 * κ) := rpow_sq ht
  have hF5 : √t * t ^ βw ≤ u * √m := by
    have e1 : √t * t ^ βw = t ^ ((1 + e₀) / 2) * t ^ (βw - e₀ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht, ← Real.rpow_add ht]; ring_nf
    have e2 : t ^ ((1 + e₀) / 2) ≤ √m := by
      rw [← sqrt_rpow ht]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [e1]
    have := rpow_le_of_le ht ht1 hκ1
    calc t ^ ((1 + e₀) / 2) * t ^ (βw - e₀ / 2) ≤ √m * u :=
          mul_le_mul e2 this (Real.rpow_pos_of_pos ht _).le (Real.sqrt_nonneg _)
      _ = u * √m := by ring
  have hF3 : (B.card + 1) * √(t ^ (1 + δ)) ≤ 2 * u := by
    rw [sqrt_rpow ht]
    have h1 : (1 : ℝ) ≤ t ^ (-ν) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith)
    have h2 : (B.card : ℝ) + 1 ≤ 2 * t ^ (-ν) := by linarith
    have h3 : t ^ (-ν) * t ^ ((1 + δ) / 2) ≤ u := by
      rw [← Real.rpow_add ht]
      exact rpow_le_of_le ht ht1 (by linarith)
    have h4 := Real.rpow_pos_of_pos ht ((1 + δ) / 2)
    calc (B.card + 1) * t ^ ((1 + δ) / 2) ≤ 2 * t ^ (-ν) * t ^ ((1 + δ) / 2) :=
          mul_le_mul_of_nonneg_right h2 h4.le
      _ = 2 * (t ^ (-ν) * t ^ ((1 + δ) / 2)) := by ring
      _ ≤ 2 * u := by linarith
  have hF4 : m ≤ 4 * u ^ 2 * t := by
    have e1 : t ^ (1 + e₀) = t * t ^ e₀ := by
      rw [Real.rpow_add ht, Real.rpow_one]
    have h1 : t ^ e₀ ≤ u ^ 2 := by rw [hu2]; exact rpow_le_of_le ht ht1 (by linarith)
    calc m ≤ 4 * t ^ (1 + e₀) := hmhi
      _ = 4 * t * t ^ e₀ := by rw [e1]; ring
      _ ≤ 4 * t * u ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 4 * u ^ 2 * t := by ring
  have hF6 : B.card * t ^ (1 + δ) ≤ u ^ 2 * m := by
    have h1 : t ^ (δ - ν - e₀) ≤ u ^ 2 := by rw [hu2]; exact rpow_le_of_le ht ht1 (by linarith)
    have e1 : t ^ (-ν) * t ^ (1 + δ) = t ^ (1 + e₀) * t ^ (δ - ν - e₀) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; ring_nf
    have hp1 := Real.rpow_pos_of_pos ht (1 + δ)
    calc (B.card : ℝ) * t ^ (1 + δ) ≤ t ^ (-ν) * t ^ (1 + δ) := mul_le_mul_of_nonneg_right hB hp1.le
      _ = t ^ (1 + e₀) * t ^ (δ - ν - e₀) := e1
      _ ≤ t ^ (1 + e₀) * u ^ 2 := mul_le_mul_of_nonneg_left h1 hpos1.le
      _ ≤ m * u ^ 2 := by nlinarith [sq_nonneg u]
      _ = u ^ 2 * m := by ring
  have hF7 : t ^ (1 + δ) ≤ u ^ 2 := by rw [hu2]; exact rpow_le_of_le ht ht1 (by linarith)
  have hηnn : 0 ≤ η := by
    have := mul_nonneg hη0 ht.le
    rwa [div_mul_cancel₀ _ ht.ne'] at this
  have hηle : η ≤ X * t ^ 2 := by
    have := mul_le_mul_of_nonneg_right hη1 ht.le
    rw [div_mul_cancel₀ _ ht.ne'] at this
    linarith [show X * t * t = X * t ^ 2 by ring]
  -- the explicit drift
  obtain ⟨hAI, hPI, hA, hP⟩ := drift_of_small (x := x) (B := B) (τ := τ) hM hsmall hc0 hp (hgr x)
    (hfour x) hx hτ hmax hm0 hξm hm1 hm2 hξb hηnn hηle hu0 hu1 huC huK2 huΦ (hlag x) hθu hsθ
    hF5 hF3 hF4 hF6 hF7
  refine ⟨hAI, hPI, ?_, ?_⟩
  · calc |∫ ω, (postA M t r B x τ (ξ ω) - preA M t r B τ) ∂μ| ≤ KA' * u * m := hA
      _ ≤ ε * m := mul_le_mul_of_nonneg_right hKA hm0.le
  · calc ∫ ω, (postP M t r B x τ (ξ ω) - preP M t r B τ) ∂μ ≤ -m ^ 2 + KP' * u * m ^ 2 := hP
      _ ≤ -m ^ 2 + ε * m ^ 2 := by
          have := mul_le_mul_of_nonneg_right hKP (sq_nonneg m); linarith
      _ = -(1 - ε) * m ^ 2 := by ring

end Anderson.Scheduling.Schedule.Replay
