module

-- Adapted from JoinsProof by Yao Xu. The tables for each family are separate from reindexing.
public import AndersonAC.S45.Definitions
public import AndersonAC.S45.GammaProof
public import AndersonAC.S45.PrestateProof
public import AndersonAC.S45.SweepEndpointProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

namespace AndersonAC.AgentS45

open AndersonAC.S45

def AnalyticPrestateStmt : Prop :=
  ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
    ∀ (n : ℕ) (t : ℝ) (s : State (Fin n)) (Λplus Wstar : Form (Fin n)),
    t < t0 → Prestate t C Λplus Wstar s →
    (∀ i, ‖s.rawLag i‖ ≤ C' * power t AndersonAC.S45.beta ∧
      |s.q i - s.p i| ≤ C' * power t AndersonAC.S45.beta ∧
      (∑ j, s.F t i j) ≤ C' ∧ ‖s.h t i i‖ ≤ C' * Real.sqrt t) ∧
    (∀ i, ‖diagonal (s.h t i) * s.h t‖^2 ≤ C' * power t (delta / 2)) ∧
    (∀ i, (s.F t ^ 3) i i ≤ C' * power t kappa * rowCap t)

def JBoundsStmt : Prop :=
  ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
    ∀ (n Ω : Type) [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State n)
    (Λplus Wstar : Form n) (S : Finset n) (ξ : n → Ω → ℝ),
    t < t0 → Prestate t C Λplus Wstar s → (∀ x ∈ S, MomentLaw μ t C (ξ x)) →
    ‖∑ x ∈ S, ∫ ω, Jinc t s x (ξ x ω) ∂μ‖ ≤ C' * power t AndersonAC.S45.beta ∧
    (∀ z : n → ℝ, (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) → ∀ u : n → ℂ,
      (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u)) +
      (∑ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u)) ≤
        C' * power t (delta / 2) * l2sq u)

def LaplacianBoundsStmt : Prop :=
  ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
    ∀ (P Ω : Type) [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State P)
    (Λplus Wstar : Form P) (S : Finset P) (ξ : P → Ω → ℝ),
    t < t0 → Prestate t C Λplus Wstar s → (∀ x ∈ S, MomentLaw μ t C (ξ x)) →
    formAbsLe (qform (∑ x ∈ S, ∫ ω, Linc t s x (ξ x ω) ∂μ))
      (qform (s.D t)) (C' * power t AndersonAC.S45.beta) ∧
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) → ∀ f : P → ℝ,
      (∑ x ∈ S, l2sq (Linc t s x (z x) *ᵥ f)) ≤
        C' * power t (delta / 2) * qform (s.D t) f ∧
      (∑ x ∈ S, l1 (Linc t s x (z x) *ᵥ f)^2) ≤ C' / t * qform (s.D t) f ∧
      (∑ x ∈ S, Wstar (Linc t s x (z x) *ᵥ f)) ≤
        C' * power t (delta / 2) * qform (s.D t) f ∧
      (∀ x ∈ S, neutral (Linc t s x (z x) *ᵥ f)))

def LagBoundsStmt : Prop :=
  ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
    ∀ (P Ω : Type) [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State P)
    (Λplus Wstar : Form P) (S : Finset P) (ξ : P → Ω → ℝ),
    t < t0 → Prestate t C Λplus Wstar s → rowNorm (s.P t) ≤ C * logFactor t →
    (∀ x ∈ S, MomentLaw μ t C (ξ x)) →
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) →
      arrayA2sq S (fun i x => lagInc t s x (z x) i) ≤
        C' * logFactor t ^ 2 * power t delta) ∧
    (∀ i, ‖∑ x ∈ S, ∫ ω, lagInc t s x (ξ x ω) i ∂μ‖ ≤
      C' * (logFactor t * (power t (2 * AndersonAC.S45.beta) + Real.sqrt t) +
        logFactor t ^ 2 * power t (delta / 2)))

def FourthBoundsStmt : Prop :=
  ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
    ∀ (P Ω : Type) [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State P)
    (Λplus Wstar : Form P) (S cols : Finset P) (ξ : P → Ω → ℝ),
    t < t0 → Prestate t C Λplus Wstar s → (∀ x ∈ S, MomentLaw μ t C (ξ x)) →
    (∀ i, |∑ x ∈ S, ∫ ω, fourthProxy t s cols i x (ξ x ω) ∂μ| ≤
      C' * power t kappa * rowCap t) ∧
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) → ∀ i,
      (∑ x ∈ S, |fourthProxy t s cols i x (z x)|^2) ≤
        C' * power t kappa * rowCap t ^ 2)

def IncrementPullbackStmt : Prop :=
  ∀ {P H : Type} [Fintype P] [Fintype H] [DecidableEq P] [DecidableEq H]
    (S : Finset P) (L : P → RMat P) (B : Matrix P H ℝ) (D : RMat P)
    (W Wstar : Form P) (C σ : ℝ) (_hC : 0 ≤ C) (_hσ : 0 ≤ σ)
    (_hL : ∀ x ∈ S, (L x).IsSymm)
    (_hneutral : ∀ x ∈ S, ∀ f, neutral (L x *ᵥ f))
    (_hD : ∀ f, qform D f ≤ C * W f)
    (_hB : ∀ v, W (B *ᵥ v) ≤ C * l2sq v)
    (_hdual : ∀ y, neutral y → l2sq (Bᵀ *ᵥ y) ≤ C * Wstar y)
    (_hstack : ∀ f, (∑ x ∈ S, Wstar (L x *ᵥ f)) ≤ σ * qform D f),
    (∑ x ∈ S, (pullback B (L x))^2) ≤ (C^3 * σ) • (1 : RMat H)

private theorem gram_dotProduct {I : Type*} [Fintype I] [DecidableEq I]
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix I I 𝕜) (u : I → 𝕜) :
    star u ⬝ᵥ ((Aᴴ * A) *ᵥ u) = (l2sq (A *ᵥ u) : 𝕜) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, l2sq]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simpa using RCLike.conj_mul ((A *ᵥ u) i)

private theorem gram_sum_dotProduct {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    {𝕜 : Type*} [RCLike 𝕜] (S : Finset P) (A : P → Matrix I I 𝕜) (u : I → 𝕜) :
    star u ⬝ᵥ ((∑ x ∈ S, (A x)ᴴ * A x) *ᵥ u) =
      (∑ x ∈ S, l2sq (A x *ᵥ u) : 𝕜) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [gram_dotProduct]

theorem table_power_half_sq {t e : ℝ} (ht : 0 < t) :
    power t e = power t (e / 2) ^ 2 := by
  unfold power
  have h := Real.rpow_mul_natCast ht.le (e / 2) 2
  change Real.rpow t (e / 2 * (2 : ℝ)) = _ at h
  have he : e / 2 * (2 : ℝ) = e := by ring
  rw [he] at h
  exact h

theorem table_gram_sum_le {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    {𝕜 : Type*} [RCLike 𝕜] (S : Finset P) (A : P → Matrix I I 𝕜) (R : ℝ)
    (hstack : ∀ u, (∑ x ∈ S, l2sq (A x *ᵥ u)) ≤ R * l2sq u) :
    (∑ x ∈ S, (A x)ᴴ * A x) ≤ R • (1 : Matrix I I 𝕜) := by
  rw [Matrix.le_iff]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have hterms : ∀ x ∈ S, IsSelfAdjoint ((A x)ᴴ * A x) := by
      intro x hx
      exact (Matrix.isHermitian_conjTranspose_mul_self (A x)).isSelfAdjoint
    have hsum : IsSelfAdjoint (∑ x ∈ S, (A x)ᴴ * A x) :=
      isSelfAdjoint_sum S hterms
    have hId : IsSelfAdjoint (R • (1 : Matrix I I 𝕜)) := by
      change star (R • (1 : Matrix I I 𝕜)) = R • (1 : Matrix I I 𝕜)
      simp
    exact (hId.sub hsum).isHermitian
  · intro u
    have hId : star u ⬝ᵥ ((R • (1 : Matrix I I 𝕜)) *ᵥ u) =
        ((R * l2sq u : ℝ) : 𝕜) := by
      rw [Matrix.smul_mulVec, dotProduct_smul]
      have hu : star u ⬝ᵥ (1 *ᵥ u) = (l2sq u : 𝕜) := by
        simpa using (gram_dotProduct (I := I) (𝕜 := 𝕜) (A := 1) u)
      rw [hu]
      simp
    have hsum := gram_sum_dotProduct S (fun x => A x) u
    have hdiff :
        star u ⬝ᵥ ((R • (1 : Matrix I I 𝕜) - ∑ x ∈ S, (A x)ᴴ * A x) *ᵥ u) =
          ((R * l2sq u - ∑ x ∈ S, l2sq (A x *ᵥ u) : ℝ) : 𝕜) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hId, hsum]
      push_cast
      rfl
    rw [hdiff]
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hstack u))

private theorem gram_sum_le_implies_stack {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    {𝕜 : Type*} [RCLike 𝕜] (S : Finset P) (A : P → Matrix I I 𝕜) (R : ℝ)
    (hgram : (∑ x ∈ S, (A x)ᴴ * A x) ≤ R • (1 : Matrix I I 𝕜)) :
    ∀ u : I → 𝕜, (∑ x ∈ S, l2sq (A x *ᵥ u)) ≤ R * l2sq u := by
  have hpos : Matrix.PosSemidef (R • (1 : Matrix I I 𝕜) -
      ∑ x ∈ S, (A x)ᴴ * A x) := Matrix.le_iff.mp hgram
  intro u
  have hId : star u ⬝ᵥ ((R • (1 : Matrix I I 𝕜)) *ᵥ u) =
      ((R * l2sq u : ℝ) : 𝕜) := by
    rw [Matrix.smul_mulVec, dotProduct_smul]
    have hu : star u ⬝ᵥ (1 *ᵥ u) = (l2sq u : 𝕜) := by
      simpa using (gram_dotProduct (I := I) (𝕜 := 𝕜) (A := 1) u)
    rw [hu]
    simp
  have hsum := gram_sum_dotProduct S A u
  have hdiff :
      star u ⬝ᵥ ((R • (1 : Matrix I I 𝕜) - ∑ x ∈ S, (A x)ᴴ * A x) *ᵥ u) =
        ((R * l2sq u - ∑ x ∈ S, l2sq (A x *ᵥ u) : ℝ) : 𝕜) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hId, hsum]
    push_cast
    rfl
  have hq := hpos.dotProduct_mulVec_nonneg u
  rw [hdiff] at hq
  exact sub_nonneg.mp (RCLike.ofReal_nonneg.mp hq)

theorem table_l2OperatorNorm_le {P : Type*} [Fintype P] [DecidableEq P]
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix P P 𝕜) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ u, l2sq (A *ᵥ u) ≤ R * l2sq u) :
    ‖A‖ ≤ Real.sqrt R := by
  rw [Matrix.cstar_norm_def]
  apply (Matrix.toEuclideanCLM (𝕜 := 𝕜) A).opNorm_le_bound (Real.sqrt_nonneg R)
  intro x
  let u : P → 𝕜 := WithLp.ofLp x
  have hx : (WithLp.toLp 2 u : EuclideanSpace 𝕜 P) = x := by simp [u]
  have hy : Matrix.toEuclideanCLM (𝕜 := 𝕜) A x =
      (WithLp.toLp 2 (A *ᵥ u) : EuclideanSpace 𝕜 P) := by
    rw [← hx, Matrix.toEuclideanCLM_toLp]
  have hnormX : ‖x‖ ^ 2 = l2sq u := by
    rw [← hx]
    simpa [l2sq] using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 u : EuclideanSpace 𝕜 P)
  have hnormY :
      ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A x‖ ^ 2 = l2sq (A *ᵥ u) := by
    rw [hy]
    simpa [l2sq] using EuclideanSpace.norm_sq_eq
      (WithLp.toLp 2 (A *ᵥ u) : EuclideanSpace 𝕜 P)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A x‖ ^ 2 ≤
      (Real.sqrt R * ‖x‖) ^ 2 := by
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A x‖ ^ 2 ≤ R * ‖x‖ ^ 2 := by
        rw [hnormY, hnormX]
        exact hA u
      _ = (Real.sqrt R * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hR]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg x))

theorem table_real_square_stack_jump {P H : Type*} [Fintype P] [DecidableEq P]
    [Fintype H] [DecidableEq H]
    (S : Finset P) (A : P → RMat H) (R : ℝ) (hR : 0 ≤ R)
    (hSymm : ∀ x ∈ S, (A x).IsSymm)
    (hstack : (∑ x ∈ S, (A x) ^ 2) ≤ R • (1 : RMat H)) :
    ∀ x ∈ S, ‖A x‖ ≤ Real.sqrt R := by
  have htranspose : (∑ x ∈ S, (A x)ᴴ * A x) = ∑ x ∈ S, (A x) ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hA : (A x)ᴴ = A x := by
      simp [Matrix.IsSymm.eq (hSymm x hx)]
    rw [hA, pow_two]
  have hgram : (∑ x ∈ S, (A x)ᴴ * A x) ≤ R • (1 : RMat H) := by
    rw [htranspose]
    exact hstack
  have hAction := gram_sum_le_implies_stack (I := H) S (fun x => A x) R hgram
  intro x hx
  have hsingle : ∀ u : H → ℝ,
      l2sq (A x *ᵥ u) ≤ ∑ y ∈ S, l2sq (A y *ᵥ u) := by
    intro u
    exact Finset.single_le_sum (f := fun y => l2sq (A y *ᵥ u))
      (fun y hy => Finset.sum_nonneg fun i _ => sq_nonneg _) hx
  exact table_l2OperatorNorm_le (A x) R hR fun u => (hsingle u).trans (hAction u)


end AndersonAC.AgentS45
