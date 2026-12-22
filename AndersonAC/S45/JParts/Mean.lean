module

public import AndersonAC.S45.JParts.Model

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

open AndersonAC.S45

def matrixMeanCost (C A M G : ℝ) :=
  2 * A * C * M + 4 * M * A ^ 2 + (G + 2 * A ^ 2) * A ^ 2 + 2 * (G + 2 * A ^ 2) * A ^ 3

theorem J_mean_explicit {P Ω : Type} [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {C A M G₂ t : ℝ}
    (hC : 1 ≤ C) (hApos : 0 < A) (hMpos : 0 < M) (hG₂pos : 0 < G₂)
    {s : State P} {Λplus Wstar : Form P} (hs : Prestate t C Λplus Wstar s)
    (hf : AnalyticRows s t A) (httK : t < 1 / (2 * (A ^ 2 + 1)))
    (S : Finset P) (ξ : P → Ω → ℝ) (hξ : ∀ x ∈ S, Measurable (ξ x))
    (hae : ∀ x ∈ S, ∀ᵐ ω ∂μ, ‖gamma t s x (ξ x ω)‖ ≤ G₂)
    (hMx : ∀ x ∈ S, ‖(∫ ω, gamma t s x (ξ x ω) ∂μ)‖ ≤
      M * Real.sqrt t * power t AndersonAC.S45.beta)
    (hSx : ∀ x ∈ S, ‖(∫ ω, gamma t s x (ξ x ω) ^ 2 ∂μ) - 1‖ ≤ G₂ * Real.sqrt t) :
    ‖∑ x ∈ S, ∫ ω, Jinc t s x (ξ x ω) ∂μ‖ ≤ matrixMeanCost C A M G₂ * power t AndersonAC.S45.beta := by
  classical
  have htt1 := hs.scale.2
  have ht : 0 < t := hs.scale.1
  have ht1 : t ≤ 1 := htt1.le
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsqrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsqrt_ne : Real.sqrt t ≠ 0 := ne_of_gt hsqrt_pos
  have hrow : ∀ r, (∑ j, s.F t r j) ≤ A := fun r => (hf.1 r).2.2.1
  have hdiag : ∀ x, ‖s.h t x x‖ ≤ A * Real.sqrt t := fun x => (hf.1 x).2.2.2
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hop : ‖s.h t‖ ≤ C / Real.sqrt t :=
    ward_h_operator_bound s t C ht hCpos hs.symmetric hs.ward
      (fun i => (hs.broad i).2.1)
  have hβnn : 0 ≤ AndersonAC.S45.beta := by norm_num [AndersonAC.S45.beta, AndersonAC.S45.delta]
  have hβ12 : AndersonAC.S45.beta ≤ 1 / 2 := by norm_num [AndersonAC.S45.beta, AndersonAC.S45.delta]
  have hβ1 : AndersonAC.S45.beta ≤ 1 := by norm_num [AndersonAC.S45.beta, AndersonAC.S45.delta]
  have hpow1 : AndersonAC.S45.power t AndersonAC.S45.beta ≤ 1 := Real.rpow_le_one ht.le ht1 hβnn
  have hpow_nn : 0 ≤ AndersonAC.S45.power t AndersonAC.S45.beta := (Real.rpow_pos_of_pos ht _).le
  have hsqrt_beta : Real.sqrt t ≤ AndersonAC.S45.power t AndersonAC.S45.beta := by
    dsimp [AndersonAC.S45.power]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hβ12
  have ht_beta : t ≤ AndersonAC.S45.power t AndersonAC.S45.beta := by
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ AndersonAC.S45.beta := Real.rpow_le_rpow_of_exponent_ge ht ht1 hβ1
  have ht_sqrt : t ≤ Real.sqrt t := by
    have h1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
    calc t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht.le).symm
      _ = Real.sqrt t * Real.sqrt t := by ring
      _ ≤ Real.sqrt t * 1 := mul_le_mul_of_nonneg_left h1 hsqrt_nn
      _ = Real.sqrt t := mul_one _
  have htsqrt_beta : t * Real.sqrt t ≤ AndersonAC.S45.power t AndersonAC.S45.beta := by
    calc t * Real.sqrt t ≤ 1 * Real.sqrt t :=
          mul_le_mul_of_nonneg_right ht1 hsqrt_nn
      _ = Real.sqrt t := one_mul _
      _ ≤ AndersonAC.S45.power t AndersonAC.S45.beta := hsqrt_beta
  have hKxx : ∀ x, ‖s.K t x x‖ ≤ A ^ 2 * t := by
    intro x
    calc ‖s.K t x x‖ = ‖s.h t x x‖ ^ 2 := by
            rw [State_K_norm]; simp [State.F, entryAbsSquare]
      _ ≤ (A * Real.sqrt t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdiag x) 2
      _ = A ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht.le]
  have hden : 0 < 2 * (A ^ 2 + 1) := by positivity
  have hKsmall : ∀ x, ‖s.K t x x‖ ≤ 1 / 2 := by
    intro x
    have h2 : A ^ 2 * t ≤ A ^ 2 * (1 / (2 * (A ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left httK.le (sq_nonneg A)
    have h3 : A ^ 2 * (1 / (2 * (A ^ 2 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hden]
      nlinarith [sq_nonneg A]
    linarith [hKxx x]
  have hγm : ∀ x ∈ S, Measurable (fun ω => gamma t s x (ξ x ω)) := by
    intro x hx
    have hmξ := hξ x hx
    dsimp [gamma]
    fun_prop
  have hγI : ∀ x ∈ S, Integrable (fun ω => gamma t s x (ξ x ω)) μ := by
    intro x hx
    exact Integrable.of_bound (hγm x hx).aestronglyMeasurable G₂ (hae x hx)
  have hγ2m : ∀ x ∈ S, Measurable (fun ω => gamma t s x (ξ x ω) ^ 2) := by
    intro x hx
    have hm := hγm x hx
    fun_prop
  have hae2 : ∀ x ∈ S, ∀ᵐ ω ∂μ, ‖gamma t s x (ξ x ω) ^ 2‖ ≤ G₂ ^ 2 := by
    intro x hx
    filter_upwards [hae x hx] with ω hω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hγ2I : ∀ x ∈ S, Integrable (fun ω => gamma t s x (ξ x ω) ^ 2) μ := by
    intro x hx
    exact Integrable.of_bound (hγ2m x hx).aestronglyMeasurable (G₂ ^ 2)
      (hae2 x hx)
  have hn2 : ‖(-2 : ℂ)‖ = 2 := by
    simp only [show (-2 : ℂ) = -(2 : ℂ) by ring, norm_neg, RCLike.norm_ofNat]
  have hμ'b : ∀ x, ‖JmeanLin μ t s S ξ x‖ ≤ 2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta := by
    intro x
    by_cases hx : x ∈ S
    · rw [JmeanLin_mem μ t s S ξ x hx, MeasureTheory.integral_const_mul,
        norm_mul, hn2]
      calc 2 * ‖(∫ ω, gamma t s x (ξ x ω) ∂μ)‖
          ≤ 2 * (M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta) :=
            mul_le_mul_of_nonneg_left (hMx x hx) (by norm_num)
        _ = 2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta := by ring
    · rw [JmeanLin_notMem μ t s S ξ x hx]
      simp only [norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le)
        hsqrt_nn) hpow_nn
  have ha_quad : ∀ x, ‖(1 : ℂ) - (1 - s.K t x x)⁻¹‖ ≤ 2 * A ^ 2 * t := by
    intro x
    have hKne : (1 : ℂ) - s.K t x x ≠ 0 := by
      intro hcon
      have heq : s.K t x x = 1 := by
        have h := eq_of_sub_eq_zero hcon
        simpa using h.symm
      have h1 : ‖s.K t x x‖ = 1 := by rw [heq, norm_one]
      linarith [hKsmall x]
    have h1 : (1 : ℂ) = ((1 : ℂ) - s.K t x x) * ((1 : ℂ) - s.K t x x)⁻¹ :=
      (mul_inv_cancel₀ hKne).symm
    have heq : (1 : ℂ) - ((1 : ℂ) - s.K t x x)⁻¹
        = -((s.K t x x) * ((1 : ℂ) - s.K t x x)⁻¹) := by
      calc (1 : ℂ) - ((1 : ℂ) - s.K t x x)⁻¹
          = ((1 : ℂ) - s.K t x x) * ((1 : ℂ) - s.K t x x)⁻¹
            - ((1 : ℂ) - s.K t x x)⁻¹ := by rw [← h1]
        _ = _ := by ring
    have hden : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) - s.K t x x‖ := by
      have htri : ‖(1 : ℂ)‖
          ≤ ‖(1 : ℂ) - s.K t x x‖ + ‖s.K t x x‖ := by
        calc ‖(1 : ℂ)‖ = ‖((1 : ℂ) - s.K t x x) + s.K t x x‖ := by
                congr 1
                abel
          _ ≤ _ := norm_add_le _ _
      simp only [norm_one] at htri
      linarith [hKsmall x]
    rw [heq, norm_neg, norm_mul, norm_inv, ← div_eq_mul_inv]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
    calc ‖s.K t x x‖ ≤ A ^ 2 * t := hKxx x
      _ = (2 * A ^ 2 * t) * (1 / 2) := by ring
      _ ≤ (2 * A ^ 2 * t) * ‖(1 : ℂ) - s.K t x x‖ :=
        mul_le_mul_of_nonneg_left hden
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg A)) ht.le)
  have hccb : ∀ x, ‖JmeanQuad μ t s S ξ x‖ ≤ (G₂ + 2 * A ^ 2) * Real.sqrt t := by
    intro x
    by_cases hx : x ∈ S
    · rw [JmeanQuad_mem μ t s S ξ x hx]
      have h1 := hSx x hx
      have h2 := ha_quad x
      have htt2 : 2 * A ^ 2 * t ≤ 2 * A ^ 2 * Real.sqrt t :=
        mul_le_mul_of_nonneg_left ht_sqrt
          (mul_nonneg (by norm_num) (sq_nonneg A))
      calc ‖(∫ ω, gamma t s x (ξ x ω) ^ 2 ∂μ) - (1 - s.K t x x)⁻¹‖
          = ‖((∫ ω, gamma t s x (ξ x ω) ^ 2 ∂μ) - 1)
            + (1 - (1 - s.K t x x)⁻¹)‖ := by
              congr 1
              abel
        _ ≤ ‖(∫ ω, gamma t s x (ξ x ω) ^ 2 ∂μ) - 1‖
            + ‖(1 : ℂ) - (1 - s.K t x x)⁻¹‖ := norm_add_le _ _
        _ ≤ G₂ * Real.sqrt t + 2 * A ^ 2 * Real.sqrt t :=
          add_le_add h1 (h2.trans htt2)
        _ = (G₂ + 2 * A ^ 2) * Real.sqrt t := by ring
    · rw [JmeanQuad_notMem μ t s S ξ x hx]
      simp only [norm_zero]
      exact mul_nonneg (add_nonneg hG₂pos.le
        (mul_nonneg (by norm_num) (sq_nonneg A))) hsqrt_nn
  -- matrix identity
  have hMat : (∑ x ∈ S, ∫ ω, Jinc t s x (ξ x ω) ∂μ)
      = (JlinRestored (s.h t) (JmeanLin μ t s S ξ) S
        - JlinCorrection (s.h t) (JmeanLin μ t s S ξ))
      + (JquadRestored (s.K t) (JmeanQuad μ t s S ξ) S
        - JquadCorrection (s.K t) (JmeanQuad μ t s S ξ)) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply]
    have hper : ∀ x ∈ S, ((∫ ω, Jinc t s x (ξ x ω) ∂μ) i j)
        = (JmeanLin μ t s S ξ x)
          * (if i = x ∨ j = x then (0 : ℂ)
            else s.h t i x * s.h t i j * s.h t x j)
        + (JmeanQuad μ t s S ξ x)
          * (if i = x ∨ j = x then (0 : ℂ) else s.K t i x * s.K t x j) := by
      intro x hx
      have hJ := Jint_eq μ t s x (ξ x) (hγI x hx) (hγ2I x hx)
      have hA : Jmodel (s.h t) x 1 0 i j
          = (if i = x ∨ j = x then (0 : ℂ)
            else s.h t i x * s.h t i j * s.h t x j) := by
        by_cases hcond : i = x ∨ j = x
        · simp [Jmodel, hcond]
        · simp [Jmodel, hcond]
      have hB : Jmodel (s.h t) x 0 1 i j
          = (if i = x ∨ j = x then (0 : ℂ) else s.K t i x * s.K t x j) := by
        by_cases hcond : i = x ∨ j = x
        · simp [Jmodel, hcond]
        · simp [Jmodel, hcond, State.K, AndersonAC.S45.entrywiseSquare,
            AndersonAC.Blueprint.entrywiseSquare]
      have hsub : (∫ ω, (gamma t s x (ξ x ω) ^ 2 - (1 - s.K t x x)⁻¹) ∂μ)
          = (∫ ω, gamma t s x (ξ x ω) ^ 2 ∂μ) - (1 - s.K t x x)⁻¹ := by
        have h := MeasureTheory.integral_sub (hγ2I x hx)
          (integrable_const ((1 - s.K t x x)⁻¹ : ℂ))
        simpa using h
      rw [hJ]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA, hB,
        hsub, JmeanLin_mem μ t s S ξ x hx, JmeanQuad_mem μ t s S ξ x hx]
    have hμ0lin : ∀ x ∉ S, (JmeanLin μ t s S ξ x) * s.h t i x * s.h t i j
        * s.h t x j = 0 := by
      intro x hx
      simp [JmeanLin_notMem μ t s S ξ x hx]
    have hμ0quad : ∀ x ∉ S, (JmeanQuad μ t s S ξ x) * s.K t i x * s.K t x j
        = 0 := by
      intro x hx
      simp [JmeanQuad_notMem μ t s S ξ x hx]
    have plin_entry : (∑ x ∈ S, (if i = x ∨ j = x then (0 : ℂ)
          else (JmeanLin μ t s S ξ x) * s.h t i x * s.h t i j * s.h t x j))
        = (∑ x ∈ S, (JmeanLin μ t s S ξ x) * s.h t i x * s.h t i j * s.h t x j)
        - ((JmeanLin μ t s S ξ i) * s.h t i i * s.h t i j ^ 2
          + (if j = i then 0 else (JmeanLin μ t s S ξ j) * s.h t i j ^ 2
            * s.h t j j)) :=
      padded_eq_restored_sub_correction _ _ _ _ _ _ (by ring) (by ring) hμ0lin
    have pquad_entry : (∑ x ∈ S, (if i = x ∨ j = x then (0 : ℂ)
          else (JmeanQuad μ t s S ξ x) * s.K t i x * s.K t x j))
        = (∑ x ∈ S, (JmeanQuad μ t s S ξ x) * s.K t i x * s.K t x j)
        - ((JmeanQuad μ t s S ξ i) * s.K t i i * s.K t i j
          + (if j = i then 0 else (JmeanQuad μ t s S ξ j) * s.K t i j
            * s.K t j j)) :=
      padded_eq_restored_sub_correction _ _ _ _ _ _ (by ring) (by ring) hμ0quad
    calc (∑ x ∈ S, ((∫ ω, Jinc t s x (ξ x ω) ∂μ) i j))
        = ∑ x ∈ S, ((JmeanLin μ t s S ξ x)
            * (if i = x ∨ j = x then (0 : ℂ)
              else s.h t i x * s.h t i j * s.h t x j)
          + (JmeanQuad μ t s S ξ x)
            * (if i = x ∨ j = x then (0 : ℂ) else s.K t i x * s.K t x j)) :=
          Finset.sum_congr rfl hper
      _ = (∑ x ∈ S, (if i = x ∨ j = x then (0 : ℂ)
            else (JmeanLin μ t s S ξ x) * s.h t i x * s.h t i j * s.h t x j))
        + (∑ x ∈ S, (if i = x ∨ j = x then (0 : ℂ)
            else (JmeanQuad μ t s S ξ x) * s.K t i x * s.K t x j)) := by
          simp only [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x _
          by_cases hcond : i = x ∨ j = x
          · simp [hcond]
          · simp only [if_neg hcond]
            ring
      _ = ((∑ x ∈ S, (JmeanLin μ t s S ξ x) * s.h t i x * s.h t i j * s.h t x j)
          - ((JmeanLin μ t s S ξ i) * s.h t i i * s.h t i j ^ 2
            + (if j = i then 0 else (JmeanLin μ t s S ξ j) * s.h t i j ^ 2
              * s.h t j j)))
        + ((∑ x ∈ S, (JmeanQuad μ t s S ξ x) * s.K t i x * s.K t x j)
          - ((JmeanQuad μ t s S ξ i) * s.K t i i * s.K t i j
            + (if j = i then 0 else (JmeanQuad μ t s S ξ j) * s.K t i j
              * s.K t j j))) := by
          rw [plin_entry, pquad_entry]
      _ = _ := by
          simp only [JlinRestored, JlinCorrection, JquadRestored,
            JquadCorrection, Matrix.sub_apply]
  -- norm bounds on the four pieces
  have hm_nn : 0 ≤ 2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMpos.le)
      hsqrt_nn) hpow_nn
  have hq_nn : 0 ≤ (G₂ + 2 * A ^ 2) * Real.sqrt t :=
    mul_nonneg (add_nonneg hG₂pos.le
      (mul_nonneg (by norm_num) (sq_nonneg A))) hsqrt_nn
  have hd_nn : 0 ≤ A * Real.sqrt t := mul_nonneg hApos.le hsqrt_nn
  have he_nn : 0 ≤ A ^ 2 * t := mul_nonneg (sq_nonneg A) ht.le
  have hRlin : ‖JlinRestored (s.h t) (JmeanLin μ t s S ξ) S‖
      ≤ A * (2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta) * ‖s.h t‖ :=
    Jlin_restored_norm s t _ S _ A hs.symmetric hm_nn hApos.le hrow
      (fun x hx => hμ'b x)
  have hDlin : ‖JlinCorrection (s.h t) (JmeanLin μ t s S ξ)‖
      ≤ 2 * (2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta) * (A * Real.sqrt t) * A :=
    Jlin_correction_norm s t _ _ _ _ hs.symmetric hm_nn hd_nn hApos.le hrow
      hdiag hμ'b
  have hRquad : ‖JquadRestored (s.K t) (JmeanQuad μ t s S ξ) S‖
      ≤ ((G₂ + 2 * A ^ 2) * Real.sqrt t) * A ^ 2 :=
    Jquad_restored_norm s t _ S _ A hs.symmetric hq_nn hApos.le hrow
      (fun x hx => hccb x)
  have hDquad : ‖JquadCorrection (s.K t) (JmeanQuad μ t s S ξ)‖
      ≤ 2 * ((G₂ + 2 * A ^ 2) * Real.sqrt t) * (A ^ 2 * t) * A :=
    Jquad_correction_norm s t _ _ _ _ hs.symmetric hq_nn he_nn hApos.le hrow
      hKxx hccb
  have eRlin : A * (2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta) * (C / Real.sqrt t)
      = (2 * A * C * M) * AndersonAC.S45.power t AndersonAC.S45.beta := by
    field_simp
  have eDlin : 2 * (2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta) * (A * Real.sqrt t) * A
      ≤ (4 * M * A ^ 2) * AndersonAC.S45.power t AndersonAC.S45.beta := by
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    have heq : 2 * (2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta) * (A * Real.sqrt t) * A
        = (4 * M * A ^ 2) * (AndersonAC.S45.power t AndersonAC.S45.beta * t) := by
      calc 2 * (2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta) * (A * Real.sqrt t) * A
          = (4 * M * A ^ 2 * AndersonAC.S45.power t AndersonAC.S45.beta) * (Real.sqrt t * Real.sqrt t) := by
            ring
        _ = (4 * M * A ^ 2) * (AndersonAC.S45.power t AndersonAC.S45.beta * t) := by rw [hsq]; ring
    have httβ : AndersonAC.S45.power t AndersonAC.S45.beta * t ≤ AndersonAC.S45.power t AndersonAC.S45.beta :=
      calc AndersonAC.S45.power t AndersonAC.S45.beta * t ≤ AndersonAC.S45.power t AndersonAC.S45.beta * 1 :=
            mul_le_mul_of_nonneg_left ht1 hpow_nn
        _ = AndersonAC.S45.power t AndersonAC.S45.beta := mul_one _
    calc 2 * (2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta) * (A * Real.sqrt t) * A
        = (4 * M * A ^ 2) * (AndersonAC.S45.power t AndersonAC.S45.beta * t) := heq
      _ ≤ (4 * M * A ^ 2) * AndersonAC.S45.power t AndersonAC.S45.beta :=
        mul_le_mul_of_nonneg_left httβ
          (mul_nonneg (mul_nonneg (by norm_num) hMpos.le) (sq_nonneg A))
  have eRquad : ((G₂ + 2 * A ^ 2) * Real.sqrt t) * A ^ 2
      ≤ ((G₂ + 2 * A ^ 2) * A ^ 2) * AndersonAC.S45.power t AndersonAC.S45.beta := by
    calc ((G₂ + 2 * A ^ 2) * Real.sqrt t) * A ^ 2
        = ((G₂ + 2 * A ^ 2) * A ^ 2) * Real.sqrt t := by ring
      _ ≤ ((G₂ + 2 * A ^ 2) * A ^ 2) * AndersonAC.S45.power t AndersonAC.S45.beta :=
        mul_le_mul_of_nonneg_left hsqrt_beta
          (mul_nonneg (add_nonneg hG₂pos.le
            (mul_nonneg (by norm_num) (sq_nonneg A))) (sq_nonneg A))
  have eDquad : 2 * ((G₂ + 2 * A ^ 2) * Real.sqrt t) * (A ^ 2 * t) * A
      ≤ (2 * (G₂ + 2 * A ^ 2) * A ^ 3) * AndersonAC.S45.power t AndersonAC.S45.beta := by
    have heq : 2 * ((G₂ + 2 * A ^ 2) * Real.sqrt t) * (A ^ 2 * t) * A
        = (2 * (G₂ + 2 * A ^ 2) * A ^ 3) * (Real.sqrt t * t) := by ring
    have httβ : Real.sqrt t * t ≤ AndersonAC.S45.power t AndersonAC.S45.beta := by
      calc Real.sqrt t * t = t * Real.sqrt t := mul_comm _ _
        _ ≤ AndersonAC.S45.power t AndersonAC.S45.beta := htsqrt_beta
    calc 2 * ((G₂ + 2 * A ^ 2) * Real.sqrt t) * (A ^ 2 * t) * A
        = (2 * (G₂ + 2 * A ^ 2) * A ^ 3) * (Real.sqrt t * t) := heq
      _ ≤ (2 * (G₂ + 2 * A ^ 2) * A ^ 3) * AndersonAC.S45.power t AndersonAC.S45.beta :=
        mul_le_mul_of_nonneg_left httβ
          (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hG₂pos.le
            (mul_nonneg (by norm_num) (sq_nonneg A)))) (pow_nonneg hApos.le 3))
  have hRlin' : ‖JlinRestored (s.h t) (JmeanLin μ t s S ξ) S‖
      ≤ (2 * A * C * M) * AndersonAC.S45.power t AndersonAC.S45.beta :=
    calc ‖JlinRestored (s.h t) (JmeanLin μ t s S ξ) S‖
        ≤ A * (2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta) * ‖s.h t‖ := hRlin
      _ ≤ A * (2 * M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta) * (C / Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hop (mul_nonneg hApos.le hm_nn)
      _ = (2 * A * C * M) * AndersonAC.S45.power t AndersonAC.S45.beta := eRlin
  have hDlin' : ‖JlinCorrection (s.h t) (JmeanLin μ t s S ξ)‖
      ≤ (4 * M * A ^ 2) * AndersonAC.S45.power t AndersonAC.S45.beta := hDlin.trans eDlin
  have hRquad' : ‖JquadRestored (s.K t) (JmeanQuad μ t s S ξ) S‖
      ≤ ((G₂ + 2 * A ^ 2) * A ^ 2) * AndersonAC.S45.power t AndersonAC.S45.beta := hRquad.trans eRquad
  have hDquad' : ‖JquadCorrection (s.K t) (JmeanQuad μ t s S ξ)‖
      ≤ (2 * (G₂ + 2 * A ^ 2) * A ^ 3) * AndersonAC.S45.power t AndersonAC.S45.beta := hDquad.trans eDquad
  calc ‖∑ x ∈ S, ∫ ω, Jinc t s x (ξ x ω) ∂μ‖
      = ‖(JlinRestored (s.h t) (JmeanLin μ t s S ξ) S
        - JlinCorrection (s.h t) (JmeanLin μ t s S ξ))
      + (JquadRestored (s.K t) (JmeanQuad μ t s S ξ) S
        - JquadCorrection (s.K t) (JmeanQuad μ t s S ξ))‖ := by rw [hMat]
    _ ≤ (‖JlinRestored (s.h t) (JmeanLin μ t s S ξ) S‖
        + ‖JlinCorrection (s.h t) (JmeanLin μ t s S ξ)‖)
      + (‖JquadRestored (s.K t) (JmeanQuad μ t s S ξ) S‖
        + ‖JquadCorrection (s.K t) (JmeanQuad μ t s S ξ)‖) := by
        calc _ ≤ ‖JlinRestored (s.h t) (JmeanLin μ t s S ξ) S
            - JlinCorrection (s.h t) (JmeanLin μ t s S ξ)‖
            + ‖JquadRestored (s.K t) (JmeanQuad μ t s S ξ) S
            - JquadCorrection (s.K t) (JmeanQuad μ t s S ξ)‖ :=
              norm_add_le _ _
          _ ≤ _ := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ ((2 * A * C * M) * AndersonAC.S45.power t AndersonAC.S45.beta + (4 * M * A ^ 2) * AndersonAC.S45.power t AndersonAC.S45.beta)
      + (((G₂ + 2 * A ^ 2) * A ^ 2) * AndersonAC.S45.power t AndersonAC.S45.beta
        + (2 * (G₂ + 2 * A ^ 2) * A ^ 3) * AndersonAC.S45.power t AndersonAC.S45.beta) :=
        add_le_add (add_le_add hRlin' hDlin') (add_le_add hRquad' hDquad')
    _ = (2 * A * C * M + 4 * M * A ^ 2 + (G₂ + 2 * A ^ 2) * A ^ 2
        + 2 * (G₂ + 2 * A ^ 2) * A ^ 3) * AndersonAC.S45.power t AndersonAC.S45.beta := by ring

/-- Signed mean estimate for the J increment (paper Lemma 4.4, mean half). -/
theorem J_bounds_mean : ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
    ∀ (P Ω : Type) [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State P)
    (Λplus Wstar : Form P) (S : Finset P) (ξ : P → Ω → ℝ),
    t < t0 → Prestate t C Λplus Wstar s → (∀ x ∈ S, MomentLaw μ t C (ξ x)) →
    ‖∑ x ∈ S, ∫ ω, Jinc t s x (ξ x ω) ∂μ‖ ≤ C' * AndersonAC.S45.power t AndersonAC.S45.beta := by
  intro C hC
  have hAnalytic : analyticPrestateHypothesis := analytic_prestate_proof
  obtain ⟨A, hApos, tA, htA, hFacts⟩ := analyticPrestate_any C hC
  obtain ⟨M, hMpos, tM, htM, hMean⟩ :=
    gamma_mean_bound_any_of_analyticPrestate hAnalytic C hC
  have hC1 : 1 ≤ 2 * C + A := by linarith
  obtain ⟨G₂, hG₂pos, tG, htG, hGamma⟩ := gamma_moments_proof (2 * C + A) hC1
  refine ⟨2 * A * C * M + 4 * M * A ^ 2 + (G₂ + 2 * A ^ 2) * A ^ 2
    + 2 * (G₂ + 2 * A ^ 2) * A ^ 3, by positivity,
    min tA (min tM (min tG (min 1 (1 / (2 * (A ^ 2 + 1)))))),
    lt_min htA (lt_min htM (lt_min htG (lt_min one_pos (by positivity)))), ?_⟩
  intro P Ω instFP instDP instMO μ instProb t s Λplus Wstar S ξ htt hs hLaw
  classical
  have httA : t < tA := lt_of_lt_of_le htt (min_le_left _ _)
  have httM : t < tM :=
    lt_of_lt_of_le htt (le_trans (min_le_right _ _) (min_le_left _ _))
  have httG : t < tG :=
    lt_of_lt_of_le htt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (min_le_left _ _)))
  have htt1 : t < 1 :=
    lt_of_lt_of_le htt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have httK : t < 1 / (2 * (A ^ 2 + 1)) :=
    lt_of_lt_of_le htt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  have ht : 0 < t := hs.scale.1
  have ht1 : t ≤ 1 := htt1.le
  have hf := hFacts P t s Λplus Wstar httA hs
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hβnn : 0 ≤ AndersonAC.S45.beta := by norm_num [AndersonAC.S45.beta, AndersonAC.S45.delta]
  have hpow1 : AndersonAC.S45.power t AndersonAC.S45.beta ≤ 1 := Real.rpow_le_one ht.le ht1 hβnn
  have hC1state : ∀ x, ‖s.g x x‖ + ‖s.r x‖ ≤ 2 * C + A := by
    intro x
    have hraw : ‖s.rawLag x‖ ≤ A * AndersonAC.S45.power t AndersonAC.S45.beta := (hf.1 x).1
    have hr : ‖s.r x‖ ≤ C := (hs.broad x).1
    have hg : ‖s.g x x‖ ≤ C + A := by
      have hAterm := mul_le_mul_of_nonneg_left hpow1 hApos.le
      calc ‖s.g x x‖ = ‖s.r x + s.rawLag x‖ := by
            congr 1
            simp [State.rawLag]
        _ ≤ ‖s.r x‖ + ‖s.rawLag x‖ := norm_add_le _ _
        _ ≤ C + A * AndersonAC.S45.power t AndersonAC.S45.beta := add_le_add hr hraw
        _ ≤ C + A := by linarith
    linarith
  have hLaw1 : ∀ x ∈ S, MomentLaw μ t (2 * C + A) (ξ x) := by
    intro x hx
    have hL := hLaw x hx
    have hCle : C ≤ 2 * C + A := by linarith [hCpos, hApos]
    have hbdd : ∀ᵐ ω ∂μ, |ξ x ω| ≤ (2 * C + A) * Real.sqrt t :=
      hL.bounded.mono fun ω hω =>
        hω.trans (mul_le_mul_of_nonneg_right hCle (Real.sqrt_nonneg t))
    exact ⟨hL.measurable, hL.mean, hL.variance, hbdd⟩
  have hae : ∀ x ∈ S, ∀ᵐ ω ∂μ, ‖gamma t s x (ξ x ω)‖ ≤ G₂ := by
    intro x hx
    have hGx := hGamma P Ω μ t s x (ξ x) ht httG (hC1state x) (hLaw1 x hx)
    exact hGx.1.mono fun ω h => h.1
  have hMx : ∀ x ∈ S,
      ‖(∫ ω, gamma t s x (ξ x ω) ∂μ)‖ ≤ M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta := by
    intro x hx
    exact hMean P Ω μ t s Λplus Wstar x (ξ x) httM hs (hLaw x hx)
  have hSx : ∀ x ∈ S,
      ‖(∫ ω, gamma t s x (ξ x ω) ^ 2 ∂μ) - 1‖ ≤ G₂ * Real.sqrt t := by
    intro x hx
    exact (hGamma P Ω μ t s x (ξ x) ht httG (hC1state x) (hLaw1 x hx)).2.2.1
  exact J_mean_explicit μ hC hApos hMpos hG₂pos hs hf httK S ξ
    (fun x hx => (hLaw x hx).measurable) hae hMx hSx

end AndersonAC.AgentS45
