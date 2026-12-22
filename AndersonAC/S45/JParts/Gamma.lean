module

-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
public import AndersonAC.S45.Definitions
public import AndersonAC.S45.GammaProof
public import AndersonAC.S45.SweepEndpointProof
public import AndersonAC.S45.PrestateProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The prestate estimates give a uniform bound on the scalar deletion
parameter used in §§4.4 and 4.7. -/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

/-- Analytic bounds on a prestate used in the estimate of the deletion parameter. -/
def analyticPrestateHypothesis : Prop :=
  ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
    ∀ (n : ℕ) (t : ℝ) (s : AndersonAC.S45.State (Fin n))
      (Λplus Wstar : AndersonAC.S45.Form (Fin n)),
    t < t0 → AndersonAC.S45.Prestate t C Λplus Wstar s →
    (∀ i, ‖s.rawLag i‖ ≤ C' * AndersonAC.S45.power t AndersonAC.S45.beta ∧
      |s.q i - s.p i| ≤ C' * AndersonAC.S45.power t AndersonAC.S45.beta ∧
      (∑ j, s.F t i j) ≤ C' ∧ ‖s.h t i i‖ ≤ C' * Real.sqrt t) ∧
    (∀ i, ‖diagonal (s.h t i) * s.h t‖ ^ 2 ≤
      C' * AndersonAC.S45.power t (AndersonAC.S45.delta / 2)) ∧
    (∀ i, (s.F t ^ 3) i i ≤
      C' * AndersonAC.S45.power t AndersonAC.S45.kappa *
        AndersonAC.S45.rowCap t)

/-- The scalar deletion parameter stays uniformly bounded on a small-scale
prestate, conditional on the analytic estimates used in the sweep lemmas. -/
theorem gamma_norm_bound_of_analyticPrestate
    (hAnalytic : analyticPrestateHypothesis) (C : ℝ) (hC : 1 ≤ C) :
    ∃ G > 0, ∃ t0 > 0,
      ∀ (n : ℕ) (t : ℝ) (s : AndersonAC.S45.State (Fin n))
        (Λplus Wstar : AndersonAC.S45.Form (Fin n)) (i : Fin n) (ξ : ℝ),
        t < t0 → AndersonAC.S45.Prestate t C Λplus Wstar s →
        |ξ| ≤ C * Real.sqrt t → ‖AndersonAC.S45.gamma t s i ξ‖ ≤ G := by
  obtain ⟨A, hApos, tA, htA, hFacts⟩ := hAnalytic C hC
  let L : ℝ := 4 * C * (C + A)
  refine ⟨4 * C, by positivity, min tA ((1 / L) ^ 2), ?_, ?_⟩
  · exact lt_min htA (by positivity)
  · intro n t s Λplus Wstar i ξ htt hPre hξ
    have ht : 0 < t := hPre.scale.1
    have ht1 : t ≤ 1 := hPre.scale.2.le
    have hCnonneg : 0 ≤ C := le_trans (by norm_num) hC
    have httA : t < tA :=
      lt_of_lt_of_le htt (min_le_left tA ((1 / L) ^ 2))
    have httSmall : t < (1 / L) ^ 2 := by
      exact lt_of_lt_of_le htt (min_le_right tA ((1 / L) ^ 2))
    have hβ : 0 ≤ AndersonAC.S45.beta := by
      norm_num [AndersonAC.S45.beta, AndersonAC.S45.delta]
    have hpow : AndersonAC.S45.power t AndersonAC.S45.beta ≤ 1 := by
      exact Real.rpow_le_one ht.le ht1 hβ
    have hLpos : 0 < L := by
      dsimp [L]
      positivity
    have hsqrtSmall : Real.sqrt t < 1 / L :=
      (Real.sqrt_lt ht.le (by positivity)).2 (by simpa using httSmall)
    have hsmallProduct : 2 * C * (C + A) * Real.sqrt t < 1 / 2 := by
      have hmul := mul_lt_mul_of_pos_left hsqrtSmall (by positivity : 0 < 2 * C * (C + A))
      have heq : 2 * C * (C + A) * (1 / L) = 1 / 2 := by
        dsimp [L]
        field_simp
        <;> ring
      linarith
    have hArow := hFacts n t s Λplus Wstar httA hPre
    have hraw : ‖s.rawLag i‖ ≤ A * AndersonAC.S45.power t AndersonAC.S45.beta :=
      (hArow.1 i).1
    have hr : ‖s.r i‖ ≤ C := (hPre.broad i).1
    have hg : ‖s.g i i‖ ≤ C + A := by
      have hpowA := mul_le_mul_of_nonneg_left hpow hApos.le
      calc
        ‖s.g i i‖ = ‖s.r i + s.rawLag i‖ := by
          congr 1
          simp [AndersonAC.S45.State.rawLag]
        _ ≤ ‖s.r i‖ + ‖s.rawLag i‖ := norm_add_le _ _
        _ ≤ C + A * AndersonAC.S45.power t AndersonAC.S45.beta :=
          add_le_add hr hraw
        _ ≤ C + A := by linarith
    have ht_le_sqrt : t ≤ Real.sqrt t := by
      have hsqrt_le_one : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
      calc
        t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht.le).symm
        _ = Real.sqrt t * Real.sqrt t := by ring
        _ ≤ Real.sqrt t * 1 := mul_le_mul_of_nonneg_left hsqrt_le_one
          (Real.sqrt_nonneg _)
        _ = Real.sqrt t := by ring
    have hnum : ‖(ξ : ℂ) + (t : ℂ) * s.r i‖ ≤ 2 * C * Real.sqrt t := by
      calc
        ‖(ξ : ℂ) + (t : ℂ) * s.r i‖ ≤
            ‖(ξ : ℂ)‖ + ‖(t : ℂ) * s.r i‖ := norm_add_le _ _
        _ = |ξ| + t * ‖s.r i‖ := by
          simp [Complex.norm_real, abs_of_pos ht]
        _ ≤ C * Real.sqrt t + t * C := by
          exact add_le_add hξ (mul_le_mul_of_nonneg_left hr ht.le)
        _ ≤ 2 * C * Real.sqrt t := by
          nlinarith [mul_le_mul_of_nonneg_right ht_le_sqrt hCnonneg]
    let q : ℂ := ((ξ : ℂ) + (t : ℂ) * s.r i) * s.g i i
    have hq : ‖q‖ ≤ 2 * C * (C + A) * Real.sqrt t := by
      calc
        ‖q‖ ≤ ‖(ξ : ℂ) + (t : ℂ) * s.r i‖ * ‖s.g i i‖ := by
          dsimp [q]
          exact norm_mul_le _ _
        _ ≤ (2 * C * Real.sqrt t) * (C + A) :=
          mul_le_mul hnum hg (norm_nonneg _) (by positivity)
        _ = 2 * C * (C + A) * Real.sqrt t := by ring
    have hqsmall : ‖q‖ < 1 / 2 := lt_of_le_of_lt hq hsmallProduct
    have hden : 1 / 2 ≤ ‖(1 : ℂ) + q‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) + q‖ + ‖q‖ := by
        calc
          ‖(1 : ℂ)‖ = ‖((1 : ℂ) + q) - q‖ := by congr 1 <;> ring
          _ ≤ ‖(1 : ℂ) + q‖ + ‖q‖ := norm_sub_le _ _
      simp only [norm_one] at htri
      linarith
    let d : ℂ := (Real.sqrt t : ℂ) * ((1 : ℂ) + q)
    have hd : Real.sqrt t / 2 ≤ ‖d‖ := by
      have hmul := mul_le_mul_of_nonneg_left hden (Real.sqrt_nonneg t)
      calc
        Real.sqrt t / 2 = Real.sqrt t * (1 / 2) := by ring
        _ ≤ Real.sqrt t * ‖(1 : ℂ) + q‖ := by nlinarith [hmul]
        _ = ‖d‖ := by
          dsimp [d]
          rw [norm_mul]
          simp [Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg t)]
    have hdpos : 0 < ‖d‖ := lt_of_lt_of_le (by positivity) hd
    have hratio : ‖(ξ : ℂ) + (t : ℂ) * s.r i‖ / ‖d‖ ≤ 4 * C := by
      rw [div_le_iff₀ hdpos]
      have hm := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 * C)
      nlinarith [hnum, hm]
    dsimp [AndersonAC.S45.gamma]
    rw [norm_div]
    simpa [q, d] using hratio

/-- The analytic lag estimate and the gamma moment expansion give the
small scalar mean needed in the signed sweep estimates. -/
theorem gamma_mean_bound_of_analyticPrestate
    (hAnalytic : analyticPrestateHypothesis) (C : ℝ) (hC : 1 ≤ C) :
    ∃ M > 0, ∃ t0 > 0,
      ∀ (n : ℕ) (Ω : Type) [mΩ : MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ)
        (s : AndersonAC.S45.State (Fin n))
        (Λplus Wstar : AndersonAC.S45.Form (Fin n)) (x : Fin n)
        (ξ : Ω → ℝ),
        t < t0 → AndersonAC.S45.Prestate t C Λplus Wstar s →
        AndersonAC.S45.MomentLaw μ t C ξ →
        ‖(∫ ω, AndersonAC.S45.gamma t s x (ξ ω) ∂μ)‖ ≤
          M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta := by
  obtain ⟨A, hApos, tA, htA, hFacts⟩ := hAnalytic C hC
  let C₁ : ℝ := 2 * C + A
  have hC₁ : 1 ≤ C₁ := by
    dsimp [C₁]
    linarith
  have hC_le : C ≤ C₁ := by
    dsimp [C₁]
    linarith
  obtain ⟨G, hGpos, tG, htG, hGamma⟩ :=
    AndersonAC.AgentS45.gamma_moments_proof C₁ hC₁
  let M : ℝ := G + A
  refine ⟨M, ?_, min tA tG, lt_min htA htG, ?_⟩
  · dsimp [M]
    positivity
  · intro n Ω mΩ μ hμ t s Λplus Wstar x ξ htt hPre hLaw
    have ht : 0 < t := hPre.scale.1
    have ht1 : t ≤ 1 := hPre.scale.2.le
    have httA : t < tA := lt_of_lt_of_le htt (min_le_left _ _)
    have httG : t < tG := lt_of_lt_of_le htt (min_le_right _ _)
    have hβpos : 0 ≤ AndersonAC.S45.beta := by
      norm_num [AndersonAC.S45.beta, AndersonAC.S45.delta]
    have hpow : AndersonAC.S45.power t AndersonAC.S45.beta ≤ 1 :=
      Real.rpow_le_one ht.le ht1 hβpos
    have ha := hFacts n t s Λplus Wstar httA hPre
    have hraw : ‖s.rawLag x‖ ≤ A * AndersonAC.S45.power t AndersonAC.S45.beta :=
      (ha.1 x).1
    have hr : ‖s.r x‖ ≤ C := (hPre.broad x).1
    have hg : ‖s.g x x‖ ≤ C + A := by
      have hAterm := mul_le_mul_of_nonneg_left hpow hApos.le
      calc
        ‖s.g x x‖ = ‖s.r x + s.rawLag x‖ := by
          congr 1
          simp [AndersonAC.S45.State.rawLag]
        _ ≤ ‖s.r x‖ + ‖s.rawLag x‖ := norm_add_le _ _
        _ ≤ C + A * AndersonAC.S45.power t AndersonAC.S45.beta :=
          add_le_add hr hraw
        _ ≤ C + A := by linarith
    have hstate : ‖s.g x x‖ + ‖s.r x‖ ≤ C₁ := by
      dsimp [C₁]
      linarith
    let law₁ : AndersonAC.S45.MomentLaw μ t C₁ ξ := {
      measurable := hLaw.measurable
      mean := hLaw.mean
      variance := hLaw.variance
      bounded := hLaw.bounded.mono fun ω hω =>
        hω.trans (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg t))
    }
    have hGm := hGamma (Fin n) Ω μ t s x ξ ht httG hstate law₁
    have hmean := hGm.2.1
    have hz : ‖s.z t x‖ ≤ Real.sqrt t *
        (A * AndersonAC.S45.power t AndersonAC.S45.beta) := by
      change ‖(Real.sqrt t : ℂ) * s.rawLag x‖ ≤ _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg t)]
      exact mul_le_mul_of_nonneg_left hraw (Real.sqrt_nonneg t)
    have hpowOrder : AndersonAC.S45.beta ≤ 1 / 2 := by
      norm_num [AndersonAC.S45.beta, AndersonAC.S45.delta]
    have hsqrtLe : Real.sqrt t ≤ AndersonAC.S45.power t AndersonAC.S45.beta := by
      dsimp [AndersonAC.S45.power]
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hpowOrder
    have htLe : t ≤ Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta := by
      calc
        t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht.le).symm
        _ = Real.sqrt t * Real.sqrt t := by ring
        _ ≤ Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta :=
          mul_le_mul_of_nonneg_left hsqrtLe (Real.sqrt_nonneg t)
    calc
      ‖(∫ ω, AndersonAC.S45.gamma t s x (ξ ω) ∂μ)‖ =
          ‖((∫ ω, AndersonAC.S45.gamma t s x (ξ ω) ∂μ) + s.z t x) - s.z t x‖ := by
            congr 1
            abel
      _ ≤ ‖(∫ ω, AndersonAC.S45.gamma t s x (ξ ω) ∂μ) + s.z t x‖ +
          ‖s.z t x‖ := norm_sub_le _ _
      _ ≤ G * t + Real.sqrt t *
          (A * AndersonAC.S45.power t AndersonAC.S45.beta) := add_le_add hmean hz
      _ ≤ (G + A) * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta := by
          have hGterm := mul_le_mul_of_nonneg_left htLe hGpos.le
          nlinarith [hGterm]

theorem gamma_reindex {P Q : Type*} (e : Q ≃ P)
    (s : AndersonAC.S45.State P) (t : ℝ) (x : P) (ξ : ℝ) :
    AndersonAC.S45.gamma t (State.reindex e s) (e.symm x) ξ =
      AndersonAC.S45.gamma t s x ξ := by
  simp [State.reindex, AndersonAC.S45.gamma, Equiv.apply_symm_apply]

/-- Ward and the positive lower bound on the diagonal imaginary part control
the operator norm of the scaled Green matrix. -/
theorem ward_h_operator_bound {P : Type*} [Fintype P] [DecidableEq P]
    (s : AndersonAC.S45.State P) (t C : ℝ) (ht : 0 < t) (hC : 0 < C)
    (hsym : s.g.IsSymm) (hward : s.ward t)
    (hp : ∀ i, 1 / C ≤ s.p i) :
    ‖s.h t‖ ≤ C / Real.sqrt t := by
  classical
  let d : Matrix P P ℂ := diagonal (fun i => (Real.sqrt (s.p i) : ℂ))
  let dInv : Matrix P P ℂ := diagonal (fun i => ((Real.sqrt (s.p i) : ℂ)⁻¹))
  let a : Matrix P P ℂ := s.h t * d
  have hpPos : ∀ i, 0 < s.p i := by
    intro i
    have hle := hp i
    have hCinv : 0 < 1 / C := by positivity
    exact lt_of_lt_of_le hCinv hle
  have hdstar : dᴴ = d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d, Matrix.diagonal_apply]
    · simp [d, Matrix.diagonal_apply, hij, Ne.symm hij]
  have hdd : d * dᴴ = diagonal (fun i => (s.p i : ℂ)) := by
    rw [hdstar]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d, Matrix.mul_apply, Matrix.diagonal_apply]
      calc
        (Real.sqrt (s.p i) : ℂ) * (Real.sqrt (s.p i) : ℂ) =
            ((Real.sqrt (s.p i)) * (Real.sqrt (s.p i)) : ℝ) := by simp
        _ = (s.p i : ℂ) := by
          have hsqrtSq : Real.sqrt (s.p i) * Real.sqrt (s.p i) = s.p i := by
            simpa [pow_two] using Real.sq_sqrt (le_of_lt (hpPos i))
          exact congrArg (fun x : ℝ => (x : ℂ)) hsqrtSq
    · simp [d, Matrix.mul_apply, Matrix.diagonal_apply, hij]
  have hdinv : d * dInv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d, dInv, Matrix.mul_apply, Matrix.diagonal_apply,
        Real.sqrt_ne_zero'.2 (hpPos i)]
    · simp [d, dInv, Matrix.mul_apply, Matrix.diagonal_apply, hij]
  have hAeq : a * aᴴ = s.h t * diagonal (fun i => (s.p i : ℂ)) * (s.h t)ᴴ := by
    calc
      a * aᴴ = s.h t * (d * dᴴ) * (s.h t)ᴴ := by
        simp [a, Matrix.conjTranspose_mul, mul_assoc]
      _ = s.h t * diagonal (fun i => (s.p i : ℂ)) * (s.h t)ᴴ := by rw [hdd]
  have hAward : a * aᴴ = AndersonAC.S45.matrixIm s.g := by
    rw [hAeq]
    exact hward
  have hNormA : ‖a‖ ^ 2 = ‖AndersonAC.S45.matrixIm s.g‖ := by
    calc
      ‖a‖ ^ 2 = ‖a * aᴴ‖ := by
        rw [pow_two, ← CStarRing.norm_self_mul_star]
        simpa [Matrix.star_eq_conjTranspose]
      _ = ‖AndersonAC.S45.matrixIm s.g‖ := congrArg norm hAward
  let c : ℂ := (2 * Complex.I * (Real.sqrt t : ℂ))⁻¹
  have hImFormula : AndersonAC.S45.matrixIm s.g =
      c • (s.h t - (s.h t)ᴴ) := by
    ext i j
    have hsij : s.g j i = s.g i j := hsym.apply i j
    have hentry : s.h t i j - star (s.h t j i) =
        (2 * Complex.I * (Real.sqrt t : ℂ)) * (s.g i j).im := by
      have hsub : s.g i j - star (s.g i j) =
          2 * (s.g i j).im * Complex.I := by
        rw [RCLike.star_def]
        exact RCLike.sub_conj _
      calc
        s.h t i j - star (s.h t j i) =
            (Real.sqrt t : ℂ) * s.g i j -
              (Real.sqrt t : ℂ) * star (s.g i j) := by
                simp [AndersonAC.S45.State.h, Matrix.smul_apply,
                  hsij, RCLike.star_def]
        _ = (Real.sqrt t : ℂ) * (s.g i j - star (s.g i j)) := by ring
        _ = (Real.sqrt t : ℂ) * (2 * (s.g i j).im * Complex.I) := by rw [hsub]
        _ = (2 * Complex.I * (Real.sqrt t : ℂ)) * (s.g i j).im := by ring
    change ((s.g i j).im : ℂ) = c * (s.h t i j - star (s.h t j i))
    rw [hentry]
    dsimp [c]
    field_simp [ne_of_gt ht] <;> ring
  have hc : ‖c‖ = 1 / (2 * Real.sqrt t) := by
    dsimp [c]
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real]
    norm_num [Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 ht)]
  have hdiff : ‖s.h t - (s.h t)ᴴ‖ ≤ 2 * ‖s.h t‖ := by
    calc
      ‖s.h t - (s.h t)ᴴ‖ ≤ ‖s.h t‖ + ‖(s.h t)ᴴ‖ := norm_sub_le _ _
      _ = 2 * ‖s.h t‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
  have hImNorm : ‖AndersonAC.S45.matrixIm s.g‖ ≤ ‖s.h t‖ / Real.sqrt t := by
    rw [hImFormula, norm_smul, hc]
    calc
      (1 / (2 * Real.sqrt t)) * ‖s.h t - (s.h t)ᴴ‖ ≤
          (1 / (2 * Real.sqrt t)) * (2 * ‖s.h t‖) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = ‖s.h t‖ / Real.sqrt t := by field_simp <;> ring
  have hInvSqrt : ∀ i, (Real.sqrt (s.p i))⁻¹ ≤ Real.sqrt C := by
    intro i
    have hCp : 1 ≤ C * s.p i := by
      have hm := mul_le_mul_of_nonneg_left (hp i) hC.le
      simpa [hC.ne'] using hm
    have hprod : 1 ≤ Real.sqrt C * Real.sqrt (s.p i) := by
      rw [← Real.sqrt_mul hC.le]
      exact Real.one_le_sqrt.mpr hCp
    have hdiv : 1 / Real.sqrt (s.p i) ≤ Real.sqrt C :=
      (div_le_iff₀ (Real.sqrt_pos.2 (hpPos i))).2 hprod
    simpa only [one_div] using hdiv
  have hDInv : ‖dInv‖ ≤ Real.sqrt C := by
    rw [Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg C)]
    intro i
    have hh := hInvSqrt i
    simpa [dInv, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (s.p i))] using hh
  have hFactor : s.h t = a * dInv := by
    calc
      s.h t = s.h t * 1 := by simp
      _ = s.h t * (d * dInv) := by rw [hdinv]
      _ = a * dInv := by simp [a, mul_assoc]
  have hAControl : ‖s.h t‖ ≤ ‖a‖ * Real.sqrt C := by
    rw [hFactor]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hDInv (norm_nonneg _))
  have hSquare : ‖s.h t‖ ^ 2 ≤ C * ‖a‖ ^ 2 := by
    calc
      ‖s.h t‖ ^ 2 ≤ (‖a‖ * Real.sqrt C) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hAControl
      _ = C * ‖a‖ ^ 2 := by
        calc
          (‖a‖ * Real.sqrt C) ^ 2 = ‖a‖ ^ 2 * (Real.sqrt C) ^ 2 := by ring
          _ = C * ‖a‖ ^ 2 := by rw [Real.sq_sqrt hC.le]; ring
  have hMain : ‖s.h t‖ ^ 2 ≤ C * (‖s.h t‖ / Real.sqrt t) := by
    calc
      ‖s.h t‖ ^ 2 ≤ C * ‖a‖ ^ 2 := hSquare
      _ = C * ‖AndersonAC.S45.matrixIm s.g‖ := by rw [hNormA]
      _ ≤ C * (‖s.h t‖ / Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hImNorm hC.le
  by_cases hzero : ‖s.h t‖ = 0
  · simpa [hzero] using (div_nonneg hC.le (Real.sqrt_nonneg t))
  · have hpos : 0 < ‖s.h t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hmul : ‖s.h t‖ * ‖s.h t‖ ≤ (C / Real.sqrt t) * ‖s.h t‖ := by
      calc
        ‖s.h t‖ * ‖s.h t‖ = ‖s.h t‖ ^ 2 := by ring
        _ ≤ C * (‖s.h t‖ / Real.sqrt t) := hMain
        _ = (C / Real.sqrt t) * ‖s.h t‖ := by ring
    exact le_of_mul_le_mul_right hmul hpos

end AndersonAC.AgentS45
