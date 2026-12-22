module

public import AndersonAC.S45.JParts.FourthLinear

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

open AndersonAC.S45


def fourthCost (C A M G : ℝ) :=
  4 * ((C ^ 2 * A ^ 3 * M ^ 4 + 1) + M * A) + 8 * G ^ 2 * A + 3 * G ^ 4

theorem fourth_mean_explicit {P Ω : Type} [Fintype P] [DecidableEq P]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C A M G t : ℝ} (hC : 1 ≤ C) (hA : 0 < A) (hM : 0 < M) (hG : 0 < G)
    {s : State P} {Λplus Wstar : Form P} (hs : Prestate t C Λplus Wstar s)
    (hf : AnalyticRows s t A) (S cols : Finset P) (ξ : P → Ω → ℝ) (i : P)
    (hξ : ∀ x ∈ S, Measurable (ξ x))
    (hgammaAE : ∀ x ∈ S, ∀ᵐ ω ∂μ, ‖gamma t s x (ξ x ω)‖ ≤ G)
    (hmean : ∀ x ∈ S, ‖∫ ω, gamma t s x (ξ x ω) ∂μ‖ ≤
      M * Real.sqrt t * power t AndersonAC.S45.beta) :
    |∑ x ∈ S, ∫ ω, fourthProxy t s cols i x (ξ x ω) ∂μ| ≤
      fourthCost C A M G * power t kappa * rowCap t := by
  classical
  let L := C ^ 2 * A ^ 3 * M ^ 4 + 1
  let D := 4 * (L + M * A) + 8 * G ^ 2 * A + 3 * G ^ 4
  have ht := hs.scale.1
  have ht1 := hs.scale.2.le
  have hH : 0 ≤ rowCap t := (Real.rpow_pos_of_pos ht _).le
  have hk : 0 ≤ power t kappa := (Real.rpow_pos_of_pos ht _).le
  have hβ : 0 ≤ power t AndersonAC.S45.beta := (Real.rpow_pos_of_pos ht _).le
  have hβ1 : power t AndersonAC.S45.beta ≤ 1 :=
    Real.rpow_le_one ht.le ht1 (by norm_num [AndersonAC.S45.beta, delta])
  have htpk : t ≤ power t kappa := by
    change t ≤ t ^ kappa
    calc
      t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ kappa := Real.rpow_le_rpow_of_exponent_ge ht ht1
        (by norm_num [kappa, delta])
  have hHpk : rowCap t ≤ power t kappa :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num [kappa, delta])
  have hrow : ∀ x, (∑ j, ‖s.h t x j‖ ^ 4) ≤ rowCap t := by
    intro x
    simpa [AndersonAC.S45.State.fourthRow] using hs.row_cap x
  have hrowsq : ∀ x, (∑ j, s.F t x j ^ 2) ≤ rowCap t := by
    intro x
    simpa only [AndersonAC.S45.State.F, entryAbsSquare, ← pow_mul] using hrow x
  let ν : P → ℂ := fun x => if x ∈ S then
    if i = x then 0 else ∫ ω, gamma t s x (ξ x ω) ∂μ else 0
  have hm : 0 ≤ M * Real.sqrt t * power t AndersonAC.S45.beta := by positivity
  have hν : ∀ x, ‖ν x‖ ≤ M * Real.sqrt t * power t AndersonAC.S45.beta := by
    intro x
    dsimp [ν]
    split_ifs with hx hix
    · simpa only [norm_zero] using hm
    · exact hmean x hx
    · simpa only [norm_zero] using hm
  have hνzero : ν i = 0 := by simp [ν]
  have hνsum : (∑ x, ν x * fourthCoeff t s cols i x) =
      ∑ x ∈ S, (∫ ω, gamma t s x (ξ x ω) ∂μ) * fourthCoeff t s cols i x := by
    simp only [ν, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hix : i = x
    · simp [hix, fourthCoeff]
    · simp [hix]
  have hrest := fourth_restored_linear_mean_bound s t C A M ν i ht ht1
    (lt_of_lt_of_le zero_lt_one hC) hA.le hM.le hs.symmetric hs.ward
    (fun x => (hs.broad x).2.1) (fun x => (hf.1 x).2.2.1) (hrow i) hν
  have hcoeff := fourthCoeff_sum_bound t s cols i ν
    (M * Real.sqrt t * power t AndersonAC.S45.beta) (A * Real.sqrt t) (rowCap t)
    hm (by positivity) hH hν hνzero (fun x => (hf.1 x).2.2.2) (hrow i)
  rw [hνsum] at hcoeff
  have herr : (M * Real.sqrt t * power t AndersonAC.S45.beta) *
      (A * Real.sqrt t) * rowCap t ≤ M * A * (rowCap t * power t kappa) := by
    calc
      _ = M * A * rowCap t * (t * power t AndersonAC.S45.beta) := by
        calc
          _ = M * A * rowCap t * power t AndersonAC.S45.beta * (Real.sqrt t) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt ht.le]; ring
      _ ≤ M * A * rowCap t * power t kappa := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_left hβ1 ht.le).trans (by simpa using htpk)
      _ = _ := by ring
  have hcoeffBound : ‖∑ x ∈ S, (∫ ω, gamma t s x (ξ x ω) ∂μ) * fourthCoeff t s cols i x‖ ≤
      (L + M * A) * (rowCap t * power t kappa) := by
    calc
      _ ≤ (∑ j, ‖s.h t i j‖ ^ 3 * ‖∑ x, ν x * s.h t i x * s.h t x j‖) +
          (M * Real.sqrt t * power t AndersonAC.S45.beta) * (A * Real.sqrt t) * rowCap t := hcoeff
      _ ≤ L * rowCap t * power t kappa + M * A * (rowCap t * power t kappa) :=
        add_le_add hrest herr
      _ = _ := by ring
  have hmatrix := fourthProxy_mean_matrix_bound μ t s cols S i ξ G (rowCap t)
    hG.le hH hs.symmetric hξ hgammaAE hrowsq
  have hcube := hf.2.2 i
  have hHsq : rowCap t ^ 2 ≤ rowCap t * power t kappa := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hHpk hH
  calc
    _ ≤ 4 * ‖∑ x ∈ S, (∫ ω, gamma t s x (ξ x ω) ∂μ) * fourthCoeff t s cols i x‖ +
        8 * G ^ 2 * (s.F t ^ 3) i i + 3 * G ^ 4 * rowCap t ^ 2 := hmatrix
    _ ≤ 4 * ((L + M * A) * (rowCap t * power t kappa)) +
        8 * G ^ 2 * (A * power t kappa * rowCap t) +
        3 * G ^ 4 * (rowCap t * power t kappa) := by gcongr
    _ = D * power t kappa * rowCap t := by dsimp [D]; ring

theorem fourth_bounds_mean : ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
    ∀ (P Ω : Type) [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State P)
    (Λplus Wstar : Form P) (S cols : Finset P) (ξ : P → Ω → ℝ),
    t < t0 → Prestate t C Λplus Wstar s → (∀ x ∈ S, MomentLaw μ t C (ξ x)) →
    (∀ i, |∑ x ∈ S, ∫ ω, fourthProxy t s cols i x (ξ x ω) ∂μ| ≤
      C' * power t kappa * rowCap t) := by
  intro C hC
  have hAnalytic : analyticPrestateHypothesis := analytic_prestate_proof
  obtain ⟨A, hA, tA, htA, hFacts⟩ := analyticPrestate_any C hC
  obtain ⟨G, hG, tG, htG, hGamma⟩ := gamma_norm_bound_any_of_analyticPrestate hAnalytic C hC
  obtain ⟨M, hM, tM, htM, hMean⟩ := gamma_mean_bound_any_of_analyticPrestate hAnalytic C hC
  let L := C ^ 2 * A ^ 3 * M ^ 4 + 1
  let D := 4 * (L + M * A) + 8 * G ^ 2 * A + 3 * G ^ 4
  refine ⟨D, by dsimp [D, L]; positivity, min tA (min tG tM),
    lt_min htA (lt_min htG htM), ?_⟩
  intro P Ω instFP instDP instMO μ instProb t s Λplus Wstar S cols ξ htt hs hLaw i
  classical
  have httA : t < tA := lt_of_lt_of_le htt (min_le_left _ _)
  have httG : t < tG := lt_of_lt_of_le htt
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have httM : t < tM := lt_of_lt_of_le htt
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have hgammaAE : ∀ x ∈ S, ∀ᵐ ω ∂μ, ‖gamma t s x (ξ x ω)‖ ≤ G := by
    intro x hx
    filter_upwards [(hLaw x hx).bounded] with ω hω
    exact hGamma P t s Λplus Wstar x (ξ x ω) httG hs hω
  exact fourth_mean_explicit μ hC hA hM hG hs (hFacts P t s Λplus Wstar httA hs)
    S cols ξ i (fun x hx => (hLaw x hx).measurable) hgammaAE
    (fun x hx => hMean P Ω μ t s Λplus Wstar x (ξ x) httM hs (hLaw x hx))

theorem fourth_bounds_proof : ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
    ∀ (P Ω : Type) [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State P)
    (Λplus Wstar : Form P) (S cols : Finset P) (ξ : P → Ω → ℝ),
    t < t0 → Prestate t C Λplus Wstar s → (∀ x ∈ S, MomentLaw μ t C (ξ x)) →
    (∀ i, |∑ x ∈ S, ∫ ω, fourthProxy t s cols i x (ξ x ω) ∂μ| ≤
      C' * power t kappa * rowCap t) ∧
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) → ∀ i,
      (∑ x ∈ S, |fourthProxy t s cols i x (z x)| ^ 2) ≤
        C' * power t kappa * rowCap t ^ 2) := by
  intro C hC
  obtain ⟨M, hM, tM, htM, hmean⟩ := fourth_bounds_mean C hC
  obtain ⟨G, hG, tG, htG, hstack⟩ :=
    fourth_bounds_square_stack_of_analyticPrestate analytic_prestate_proof C hC
  refine ⟨max M G, lt_of_lt_of_le hM (le_max_left _ _), min tM tG,
    lt_min htM htG, ?_⟩
  intro P Ω instFP instDP instMO μ instProb t s Λplus Wstar S cols ξ htt hs hLaw
  have hpk : 0 ≤ power t kappa := (Real.rpow_pos_of_pos hs.scale.1 _).le
  have hH : 0 ≤ rowCap t := (Real.rpow_pos_of_pos hs.scale.1 _).le
  constructor
  · intro i
    exact (hmean P Ω μ t s Λplus Wstar S cols ξ
      (lt_of_lt_of_le htt (min_le_left _ _)) hs hLaw i).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left M G) hpk) hH)
  · intro z hz i
    exact (hstack P Ω μ t s Λplus Wstar S cols ξ
      (lt_of_lt_of_le htt (min_le_right _ _)) hs hLaw z hz i).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right M G) hpk) (sq_nonneg _))

end AndersonAC.AgentS45
