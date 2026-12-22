module

-- Adapted from JoinsProof by Yao Xu. The tables for each family are separate from reindexing.
public import AndersonAC.S45.TableGram

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

namespace AndersonAC.AgentS45

open AndersonAC.S45

private theorem pad_isSymm {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (A : Matrix S S ℝ) (hA : A.IsSymm) : (pad S A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [pad, hi, hj, hA.apply]
  · simp [pad, hi, hj]
  · simp [pad, hi, hj]
  · simp [pad, hi, hj]

private theorem laplacian_isSymm {P : Type*} [Fintype P] [DecidableEq P]
    (A : RMat P) (hA : A.IsSymm) : (laplacian A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases hij : i = j
  · subst j
    rfl
  · simp [laplacian, hij, Ne.symm hij, hA.apply i j]

private theorem Ledge_isSymm {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : State P) (x : P) (ξ : ℝ) (hs : s.g.IsSymm) :
    (Ledge t s x ξ).IsSymm := by
  have hh : (s.h t).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp [State.h, hs.apply i j]
  have hF : (s.F t).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp [State.F, entryAbsSquare, hh.apply i j]
  apply Matrix.IsSymm.ext
  intro i j
  unfold Ledge
  rw [hh.apply i j, hh.apply x j, hh.apply i x,
    hF.apply x j, hF.apply i x]
  ring

private theorem Linc_isSymm {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : State P) (x : P) (ξ : ℝ) (hs : s.g.IsSymm) :
    (Linc t s x ξ).IsSymm := by
  unfold Linc
  exact pad_isSymm (survivors x) _ (laplacian_isSymm _ (Ledge_isSymm t s x ξ hs))

private theorem pullback_isSymm {P H : Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H] (B : Matrix P H ℝ) (A : RMat P)
    (hA : A.IsSymm) : (pullback B A).IsSymm := by
  unfold pullback
  change (Bᵀ * A * B)ᵀ = Bᵀ * A * B
  simp [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

private theorem qform_pullback {P H : Type*} [Fintype P] [Fintype H]
    [DecidableEq P] (B : Matrix P H ℝ) (A : RMat P) (v : H → ℝ) :
    qform (pullback B A) v = qform A (B *ᵥ v) := by
  change dotProduct v (((Bᵀ * A) * B) *ᵥ v) =
    dotProduct (B *ᵥ v) (A *ᵥ (B *ᵥ v))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private def pullbackLinearMap {P H : Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H] (B : Matrix P H ℝ) :
    RMat P →ₗ[ℝ] RMat H where
  toFun := pullback B
  map_add' A A' := by
    ext i j
    simp [pullback, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    ext i j
    simp [pullback, Matrix.mul_smul, Matrix.smul_mul]

private noncomputable def pullbackContinuousMap {P H : Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H] (B : Matrix P H ℝ) :
    RMat P →L[ℝ] RMat H where
  toLinearMap := pullbackLinearMap B
  cont := LinearMap.continuous_of_finiteDimensional (pullbackLinearMap B)

private def LedgeAtGamma {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : State P) (x : P) (g : ℂ) : RMat (survivors x) :=
  fun i j => s.p i * s.p j *
    (-2 * (g * star (s.h t i j) * s.h t i x * s.h t x j).re +
      (‖g‖ ^ 2 - s.p x / (s.q x - s.p x * s.F t x x)) *
        s.F t i x * s.F t x j)

private def LincAtGamma {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : State P) (x : P) (g : ℂ) : RMat P :=
  pad (survivors x) (laplacian (LedgeAtGamma t s x g))

private def laplacianLinearMap {P : Type*} [Fintype P] [DecidableEq P] :
    RMat P →ₗ[ℝ] RMat P where
  toFun := laplacian
  map_add' A B := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hsum :
          (∑ k, if k = i then 0 else (A + B) i k) =
            (∑ k, if k = i then 0 else A i k) +
              (∑ k, if k = i then 0 else B i k) := by
        calc
          (∑ k, if k = i then 0 else (A + B) i k) =
              ∑ k, ((if k = i then 0 else A i k) + (if k = i then 0 else B i k)) := by
                apply Finset.sum_congr rfl
                intro k hk
                by_cases hki : k = i <;> simp [hki]
          _ = _ := by rw [Finset.sum_add_distrib]
      calc
        laplacian (A + B) i i =
            (∑ k, if k = i then 0 else (A + B) i k) := by
              dsimp [laplacian]
              rw [if_pos rfl]
        _ = _ := hsum
        _ = (laplacian A + laplacian B) i i := by
              dsimp [laplacian]
              rw [if_pos rfl, if_pos rfl]
    · simp [laplacian, hij]
      ring
  map_smul' c A := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [laplacian, Finset.mul_sum]
    · simp [laplacian, hij]

private def padLinearMap {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) : Matrix S S ℝ →ₗ[ℝ] RMat P where
  toFun := pad S
  map_add' A B := by
    ext i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [pad, hi, hj]
  map_smul' c A := by
    ext i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [pad, hi, hj]

theorem table_Linc_integrable_of_gamma_bound {Ω P : Type} [MeasurableSpace Ω]
    [Fintype P] [DecidableEq P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : State P) (x : P)
    (t : ℝ) (ξ : Ω → ℝ) (hξ : Measurable ξ) (G : ℝ)
    (hγ : ∀ᵐ ω ∂μ, ‖gamma t s x (ξ ω)‖ ≤ G) :
    Integrable (fun ω => Linc t s x (ξ ω)) μ := by
  let F : ℂ → RMat P := fun g => LincAtGamma t s x g
  have hEdge : Continuous (fun g => LedgeAtGamma t s x g) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    dsimp [LedgeAtGamma]
    fun_prop
  have hLap : Continuous (laplacianLinearMap (P := survivors x)) :=
    LinearMap.continuous_of_finiteDimensional (laplacianLinearMap (P := survivors x))
  have hPad : Continuous (padLinearMap (P := P) (survivors x)) :=
    LinearMap.continuous_of_finiteDimensional (padLinearMap (P := P) (survivors x))
  have hF : Continuous F := by
    change Continuous (fun g => padLinearMap (survivors x)
      (laplacianLinearMap (P := survivors x) (LedgeAtGamma t s x g)))
    exact hPad.comp (hLap.comp hEdge)
  let N : ℂ → ℝ := fun g => ‖F g‖
  have hN : Continuous N := continuous_norm.comp hF
  let Kball : Set ℂ := Metric.closedBall 0 G
  have hKball : IsCompact Kball := by
    simpa [Kball] using isCompact_closedBall (0 : ℂ) G
  have hBdd : BddAbove (N '' Kball) := hKball.bddAbove_image hN.continuousOn
  rcases hBdd with ⟨M, hM⟩
  let M' := max M 0
  have hbound : ∀ᵐ ω ∂μ,
      ‖LincAtGamma t s x (gamma t s x (ξ ω))‖ ≤ M' := by
    filter_upwards [hγ] with ω hω
    have hmem : gamma t s x (ξ ω) ∈ Kball := by
      simpa [Kball, Metric.mem_closedBall, dist_eq_norm] using hω
    have hmem' : N (gamma t s x (ξ ω)) ∈ N '' Kball :=
      ⟨gamma t s x (ξ ω), hmem, rfl⟩
    change N (gamma t s x (ξ ω)) ≤ M'
    exact (hM hmem').trans (le_max_left M 0)
  have hγmeas : Measurable (fun ω => gamma t s x (ξ ω)) := by
    unfold gamma
    fun_prop
  have hmeas : Measurable (fun ω => LincAtGamma t s x (gamma t s x (ξ ω))) :=
    hF.measurable.comp hγmeas
  have hInt : Integrable (fun ω => LincAtGamma t s x (gamma t s x (ξ ω))) μ :=
    ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded hbound⟩
  have hEq : (fun ω => Linc t s x (ξ ω)) =
      fun ω => LincAtGamma t s x (gamma t s x (ξ ω)) := by
    funext ω
    rfl
  simpa only [hEq]

private theorem integral_pullback_sum {Ω P H : Type*} [MeasurableSpace Ω]
    [Fintype P] [Fintype H] [DecidableEq P] [DecidableEq H]
    (μ : Measure Ω) (S : Finset P) (B : Matrix P H ℝ)
    (Y : P → Ω → RMat P) (hInt : ∀ x ∈ S, Integrable (Y x) μ) :
    (∑ x ∈ S, ∫ ω, pullback B (Y x ω) ∂μ) =
      pullback B (∑ x ∈ S, ∫ ω, Y x ω ∂μ) := by
  calc
    (∑ x ∈ S, ∫ ω, pullback B (Y x ω) ∂μ) =
        ∑ x ∈ S, pullback B (∫ ω, Y x ω ∂μ) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact (pullbackContinuousMap B).integral_comp_comm (hInt x hx)
    _ = pullback B (∑ x ∈ S, ∫ ω, Y x ω ∂μ) := by
          change ∑ x ∈ S, pullbackLinearMap B (∫ ω, Y x ω ∂μ) = _
          exact (map_sum (pullbackLinearMap B) (fun x => ∫ ω, Y x ω ∂μ) S).symm

private noncomputable def transposeContinuousMap {P : Type*} [Fintype P]
    [DecidableEq P] : RMat P →L[ℝ] RMat P where
  toLinearMap := (Matrix.transposeLinearEquiv P P ℝ ℝ).toLinearMap
  cont := LinearMap.continuous_of_finiteDimensional _

private theorem integral_isSymm {Ω P : Type*} [MeasurableSpace Ω] [Fintype P]
    [DecidableEq P] (μ : Measure Ω) (F : Ω → RMat P) (hInt : Integrable F μ)
    (hF : ∀ ω, (F ω).IsSymm) : (∫ ω, F ω ∂μ).IsSymm := by
  have hcomp : (∫ ω, (F ω)ᵀ ∂μ) = (∫ ω, F ω ∂μ)ᵀ := by
    simpa [transposeContinuousMap, Matrix.transposeLinearEquiv] using
      (transposeContinuousMap (P := P)).integral_comp_comm hInt
  change (∫ ω, F ω ∂μ)ᵀ = ∫ ω, F ω ∂μ
  calc
    (∫ ω, F ω ∂μ)ᵀ = ∫ ω, (F ω)ᵀ ∂μ := hcomp.symm
    _ = ∫ ω, F ω ∂μ := integral_congr_ae
      (Filter.Eventually.of_forall fun ω => (hF ω).eq)

private theorem finite_sum_isSymm {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (A : P → RMat P) (hA : ∀ x ∈ S, (A x).IsSymm) :
    (∑ x ∈ S, A x).IsSymm := by
  change (∑ x ∈ S, A x)ᵀ = ∑ x ∈ S, A x
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun x hx => (hA x hx).eq

private theorem real_symm_opNorm_le_of_qform {P : Type*} [Fintype P] [DecidableEq P]
    (A : RMat P) (R : ℝ) (hR : 0 ≤ R) (hA : A.IsSymm)
    (hquad : ∀ v, |qform A v| ≤ R * l2sq v) : ‖A‖ ≤ R := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hHerm : A.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA
  have hT : T.IsSymmetric := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) A :
      EuclideanSpace ℝ P →ₗ[ℝ] EuclideanSpace ℝ P).IsSymmetric
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have hnorm : ‖A‖ = ‖T‖ := by
    dsimp [T]
    exact Matrix.cstar_norm_def A
  rw [hnorm, T.norm_eq_iSup_rayleighQuotient hT]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · subst x
    simpa using hR
  let v : P → ℝ := WithLp.ofLp x
  have hx' : (WithLp.toLp 2 v : EuclideanSpace ℝ P) = x := by simp [v]
  have hnormSq : ‖x‖ ^ 2 = l2sq v := by
    rw [← hx']
    simpa [l2sq] using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : EuclideanSpace ℝ P)
  have hform : T.reApplyInnerSelf x = qform A v := by
    rw [← hx']
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, real_inner_comm,
      Matrix.inner_toEuclideanCLM]
    simp [qform, dotProduct]
  have hnum : |T.reApplyInnerSelf x| ≤ R * ‖x‖ ^ 2 := by
    rw [hform, hnormSq]
    exact hquad v
  have hden : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_pos hden]
  exact (div_le_iff₀ hden).2 hnum

/-- Convert the Laplacian form mean into an operator-norm bound after pullback. -/
theorem l_mean_from_form {Ω P H : Type} [MeasurableSpace Ω]
    [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t C K : ℝ) (s : State P) (S : Finset P) (B : Matrix P H ℝ)
    (W : Form P) (ξ : P → Ω → ℝ)
    (ht : 0 < t) (hC : 0 ≤ C) (hK : 0 ≤ K) (hsym : s.g.IsSymm)
    (hD : ∀ f, qform (s.D t) f ≤ C * W f)
    (hB : ∀ v, W (B *ᵥ v) ≤ C * l2sq v)
    (hForm : formAbsLe
      (qform (∑ x ∈ S, ∫ ω, Linc t s x (ξ x ω) ∂μ))
      (qform (s.D t)) (K * power t AndersonAC.S45.beta))
    (hInt : ∀ x ∈ S, Integrable (fun ω => Linc t s x (ξ x ω)) μ) :
    ‖∑ x ∈ S, ∫ ω, pullback B (Linc t s x (ξ x ω)) ∂μ‖ ≤
      C ^ 2 * K * power t AndersonAC.S45.beta := by
  let G : RMat P := ∑ x ∈ S, ∫ ω, Linc t s x (ξ x ω) ∂μ
  have hterms : ∀ x ∈ S, (∫ ω, Linc t s x (ξ x ω) ∂μ).IsSymm := by
    intro x hx
    exact integral_isSymm μ _ (hInt x hx)
      (fun ω => Linc_isSymm t s x (ξ x ω) hsym)
  have hGsym : G.IsSymm := finite_sum_isSymm S
    (fun x => ∫ ω, Linc t s x (ξ x ω) ∂μ) hterms
  have hmean :
      (∑ x ∈ S, ∫ ω, pullback B (Linc t s x (ξ x ω)) ∂μ) = pullback B G := by
    simpa [G] using integral_pullback_sum μ S B
      (fun x ω => Linc t s x (ξ x ω)) hInt
  have hQnonneg : 0 ≤ K * power t AndersonAC.S45.beta :=
    mul_nonneg hK (Real.rpow_nonneg ht.le _)
  let R := C ^ 2 * K * power t AndersonAC.S45.beta
  have hR : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (mul_nonneg (sq_nonneg C) hK) (Real.rpow_nonneg ht.le _)
  have hqform : ∀ v, |qform (pullback B G) v| ≤ R * l2sq v := by
    intro v
    rw [qform_pullback]
    have hDbound : qform (s.D t) (B *ᵥ v) ≤ C ^ 2 * l2sq v := by
      calc
        qform (s.D t) (B *ᵥ v) ≤ C * W (B *ᵥ v) := hD _
        _ ≤ C * (C * l2sq v) := mul_le_mul_of_nonneg_left (hB v) hC
        _ = C ^ 2 * l2sq v := by ring
    calc
      |qform G (B *ᵥ v)| ≤
          (K * power t AndersonAC.S45.beta) * qform (s.D t) (B *ᵥ v) := hForm _
      _ ≤ (K * power t AndersonAC.S45.beta) * (C ^ 2 * l2sq v) :=
          mul_le_mul_of_nonneg_left hDbound hQnonneg
      _ = R * l2sq v := by dsimp [R]; ring
  have hMnorm := real_symm_opNorm_le_of_qform (pullback B G) R hR
    (pullback_isSymm B G hGsym) hqform
  rw [hmean]
  exact hMnorm

/-- Pull the Laplacian square stack through the extension matrix and obtain
single-increment operator bounds. -/
theorem l_square_jump_from_bounds {P H : Type} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H]
    (t C K scalarC : ℝ) (hscalar : 0 ≤ scalarC) (s : State P) (S : Finset P) (B : Matrix P H ℝ)
    (W Wstar : Form P) (ht : 0 < t) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hsym : s.g.IsSymm)
    (hD : ∀ f, qform (s.D t) f ≤ C * W f)
    (hB : ∀ v, W (B *ᵥ v) ≤ C * l2sq v)
    (hdual : ∀ y, neutral y → l2sq (Bᵀ *ᵥ y) ≤ C * Wstar y)
    (hLap : ∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ scalarC * Real.sqrt t) → ∀ f : P → ℝ,
      (∑ x ∈ S, Wstar (Linc t s x (z x) *ᵥ f)) ≤
        K * power t (delta / 2) * qform (s.D t) f ∧
      (∀ x ∈ S, neutral (Linc t s x (z x) *ᵥ f)))
    (hInc : IncrementPullbackStmt) :
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ scalarC * Real.sqrt t) →
      (∑ x ∈ S, (pullback B (Linc t s x (z x))) ^ 2) ≤
        (C ^ 3 * K * power t (delta / 2)) • (1 : RMat H)) ∧
    (∀ x ∈ S, ∀ z, |z| ≤ scalarC * Real.sqrt t →
      ‖pullback B (Linc t s x z)‖ ≤
        (Real.sqrt (C ^ 3 * K) + 1) * power t (delta / 4)) := by
  let σ := K * power t (delta / 2)
  let Q := C ^ 3 * K
  let R := C ^ 3 * σ
  have hσ : 0 ≤ σ := mul_nonneg hK (Real.rpow_nonneg ht.le _)
  have hQ : 0 ≤ Q := mul_nonneg (pow_nonneg hC _) hK
  have hR : 0 ≤ R := mul_nonneg (pow_nonneg hC _) hσ
  have hpow : power t (delta / 2) = power t (delta / 4) ^ 2 := by
    have h := table_power_half_sq (t := t) (e := delta / 2) ht
    have he : (delta / 2) / 2 = delta / 4 := by ring
    rw [he] at h
    exact h
  have hReq : R = Q * power t (delta / 2) := by
    dsimp [R, Q, σ]
    ring
  have hcoeff : Q ≤ (Real.sqrt Q + 1) ^ 2 := by
    nlinarith [Real.sq_sqrt hQ, Real.sqrt_nonneg Q]
  have hhalf : 0 ≤ power t (delta / 4) := (Real.rpow_pos_of_pos ht _).le
  constructor
  · intro z hz
    have hL : ∀ x ∈ S, (Linc t s x (z x)).IsSymm := by
      intro x hx
      exact Linc_isSymm t s x (z x) hsym
    have hneutral : ∀ x ∈ S, ∀ f, neutral (Linc t s x (z x) *ᵥ f) := by
      intro x hx f
      exact (hLap z hz f).2 x hx
    have hstack : ∀ f,
        (∑ x ∈ S, Wstar (Linc t s x (z x) *ᵥ f)) ≤ σ * qform (s.D t) f := by
      intro f
      simpa [σ] using (hLap z hz f).1
    have hbound := hInc (P := P) (H := H) S (fun x => Linc t s x (z x)) B
      (s.D t) W Wstar C σ hC hσ hL hneutral hD hB hdual hstack
    simpa [σ, R, mul_assoc] using hbound
  · intro x hx z hz
    let Z : P → ℝ := fun y => if y = x then z else 0
    let Lfun : P → RMat P := fun y => Linc t s y (Z y)
    let A : P → RMat H := fun y => pullback B (Lfun y)
    have hzs : ∀ y ∈ S, |Z y| ≤ scalarC * Real.sqrt t := by
      intro y hy
      by_cases hyx : y = x
      · subst y
        simpa [Z] using hz
      · simpa [Z, hyx] using mul_nonneg hscalar (Real.sqrt_nonneg t)
    have hLsym : ∀ y ∈ S, (Lfun y).IsSymm := by
      intro y hy
      exact Linc_isSymm t s y (if y = x then z else 0) hsym
    have hAsym : ∀ y ∈ S, (A y).IsSymm := by
      intro y hy
      exact pullback_isSymm B _ (hLsym y hy)
    have hneutral : ∀ y ∈ S, ∀ f, neutral (Lfun y *ᵥ f) := by
      intro y hy f
      exact (hLap Z hzs f).2 y hy
    have hstack : ∀ f, (∑ y ∈ S, Wstar (Lfun y *ᵥ f)) ≤ σ * qform (s.D t) f := by
      intro f
      simpa [σ] using (hLap Z hzs f).1
    have hmat : (∑ y ∈ S, (A y) ^ 2) ≤ R • (1 : RMat H) := by
      have h := hInc (P := P) (H := H) S Lfun B (s.D t) W Wstar C σ
        hC hσ hLsym hneutral hD hB hdual hstack
      simpa [A, R, σ, Lfun] using h
    have hjump := table_real_square_stack_jump (P := P) (H := H) S A R hR hAsym hmat x hx
    have hlarge : R ≤ ((Real.sqrt Q + 1) * power t (delta / 4)) ^ 2 := by
      rw [hReq, hpow]
      calc
        Q * power t (delta / 4) ^ 2 ≤
            (Real.sqrt Q + 1) ^ 2 * power t (delta / 4) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        _ = ((Real.sqrt Q + 1) * power t (delta / 4)) ^ 2 := by ring
    have htarget_nonneg : 0 ≤ (Real.sqrt Q + 1) * power t (delta / 4) :=
      mul_nonneg (by positivity) hhalf
    have hroot : Real.sqrt R ≤ (Real.sqrt Q + 1) * power t (delta / 4) := by
      apply le_of_sq_le_sq ?_ htarget_nonneg
      rw [Real.sq_sqrt hR]
      exact hlarge
    have hA : A x = pullback B (Linc t s x z) := by simp [A, Lfun, Z]
    rw [hA] at hjump
    exact hjump.trans hroot


end AndersonAC.AgentS45
