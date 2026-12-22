module

public import General.LagGuard
public import General.Costs
public import AndersonAC.S45.PullbackJoin

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! All four increment families. Pullback and normalization arguments
adapted from Yao Xu, JoinsProof (Apache 2.0). The conditional variance
and pathwise scalar radius are independent of the analytic constants. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open S45 MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

def aggregateCost (C A G : ℝ) :=
  let j := matrixMeanCost C A G G + 2 * matrixStackCost A G
  let l := lapCost C A G
  let f := fourthCost C A G G + rowStackCost A G
  2 + j + C^2*l + C^3*l + lagCost C A G + f

def radius (t L v : ℝ) := L * Real.sqrt v / Real.sqrt t

theorem radius_eq {t L v : ℝ} (ht : 0 < t) :
    radius t L v * Real.sqrt t = L * Real.sqrt v :=
  div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne'

private theorem sq_jump {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x + 1 ≤ x + 2 := by
  nlinarith [Real.sq_sqrt hx,sq_nonneg (Real.sqrt x - 1)]

set_option maxHeartbeats 2000000 in
theorem Inputs.combine {P H Ω : Type} [Fintype P] [Fintype H] [DecidableEq P]
    [DecidableEq H] [MeasurableSpace Ω] {C A t L v : ℝ}
    {Λplus Wstar : Form P} {s : State P} (T : Inputs C A t L v s Λplus Wstar)
    (hcut : lapSmall C * power t S45.beta ≤ 1 / (4*C))
    (hguard : lagGuard C A (envelope C A * L) t)
    (hProw : rowNorm (s.P t) ≤ C * logFactor t)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S cols : Finset P) (ξ : P → Ω → ℝ)
    (hMom : ∀ x ∈ S, MomentLaw μ v L (ξ x))
    (W : Form P) (B : Matrix P H ℝ)
    (hD : ∀ f, qform (s.D t) f ≤ C * W f)
    (hB : ∀ w, W (B *ᵥ w) ≤ C * l2sq w)
    (hdual : ∀ y, neutral y → l2sq (Bᵀ *ᵥ y) ≤ C * Wstar y)
    (Kout : ℝ) (hout : aggregateCost C A (envelope C A * L) ≤ Kout) :
    FamilyTable μ t (radius t L v) Kout s S cols B ξ := by
  have hpre := T.pre
  have hC := T.constant
  have hC0 := zero_le_one.trans hC
  have hA := T.positive
  let G := envelope C A * L
  have hg : 0 < G := T.env_pos
  let KJ := matrixMeanCost C A G G + 2 * matrixStackCost A G
  let KL := lapCost C A G
  let Klag := lagCost C A G
  let Kfour := fourthCost C A G G + rowStackCost A G
  have hjm : 0 ≤ matrixMeanCost C A G G := by unfold matrixMeanCost; positivity
  have hjs : 0 ≤ 2 * matrixStackCost A G := by unfold matrixStackCost; positivity
  have hfm : 0 ≤ fourthCost C A G G := by unfold fourthCost; positivity
  have hfs : 0 ≤ rowStackCost A G := by unfold rowStackCost; positivity
  have hKJ0 : 0 ≤ KJ := add_nonneg hjm hjs
  have hKfour0 : 0 ≤ Kfour := add_nonneg hfm hfs
  have hKL0 : 0 ≤ KL := (lap_growth hC0 hA.le hg.le le_rfl).right
  have hKlag0 : 0 ≤ Klag := (lag_growth hC0 hA.le hg.le le_rfl).right
  have hC2 : 0 ≤ C^2 * KL := by positivity
  have hC3 : 0 ≤ C^3 * KL := by positivity
  change 2 + KJ + C^2*KL + C^3*KL + Klag + Kfour ≤ Kout at hout
  have hJcoef : KJ ≤ Kout := by linarith
  have hLmeanCoef : C^2 * KL ≤ Kout := by linarith
  have hLsquareCoef : C^3 * KL ≤ Kout := by linarith
  have hLjumpCoef : Real.sqrt (C^3*KL) + 1 ≤ Kout := by linarith [sq_jump hC3]
  have hJjumpCoef : Real.sqrt KJ + 1 ≤ Kout := by linarith [sq_jump hKJ0]
  have hLagCoef : Klag ≤ Kout := by linarith
  have hLagJumpCoef : Klag + 1 ≤ Kout := by linarith
  have hFourCoef : Kfour + 1 ≤ Kout := by linarith
  have hRad : 0 ≤ radius t L v := by
    have := T.size
    unfold radius
    positivity
  have rad := radius_eq (L := L) (v := v) hpre.scale.1
  have hd : 0 ≤ power t (delta / 2) := Real.rpow_nonneg hpre.scale.1.le _
  have hk : 0 ≤ power t kappa := Real.rpow_nonneg hpre.scale.1.le _
  have hrc : 0 ≤ rowCap t := Real.rpow_nonneg hpre.scale.1.le _
  have hJmean := (T.kernel_mean μ S ξ hMom).trans
    (mul_le_mul_of_nonneg_right (show matrixMeanCost C A G G ≤ KJ from
      le_add_of_nonneg_right hjs) (show 0 ≤ power t S45.beta from Real.rpow_nonneg hpre.scale.1.le _))
  have hJtable := j_table_estimates t (radius t L v) KJ s S hpre.scale.1 hRad hKJ0 (by
    intro z hz u
    rw [rad] at hz
    exact (T.kernel_stacks S z hz u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hjm) hd)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hInt : ∀ x ∈ S, Integrable (fun ω => Linc t s x (ξ x ω)) μ := by
    intro x hx
    apply table_Linc_integrable_of_gamma_bound μ s x t (ξ x) (hMom x hx).measurable G
    filter_upwards [(hMom x hx).bounded] with ω hw
    exact (T.pathwise x hw).2
  obtain ⟨hLform,hLstack⟩ := T.laplacian_bounds hcut μ S ξ hMom
  have hLtable := l_square_jump_from_bounds t C KL (radius t L v) hRad s S B W Wstar
    hpre.scale.1 hC0 hKL0 hpre.symmetric hD hB hdual (by
      intro z hz f
      rw [rad] at hz
      exact (hLstack z hz f).2.2) incrementPullback_holds
  have hLmean := l_mean_from_form μ t C KL s S B W ξ hpre.scale.1 hC0 hKL0
    hpre.symmetric hD hB hLform hInt
  obtain ⟨hLagarray,hLagmean⟩ := T.lag_bounds hguard hProw μ S ξ hMom
  have hLagtable := lag_table_estimates μ t (radius t L v) Klag s S ξ hpre.scale.1
    hpre.scale.2 hRad hKlag0 hLagmean (by rw [rad]; exact hLagarray)
  have hFourthtable := normalized_row_estimates μ t (radius t L v) Kfour s S cols ξ
    hpre.scale.1 hKfour0 (fun i => (T.row_mean μ S cols ξ hMom i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hfs) hk) hrc)) (by
      intro z hz i
      rw [rad] at hz
      exact (T.row_stack S cols z hz i).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hfm) hk) (sq_nonneg _)))
  have hlog0 : 0 ≤ logFactor t := table_logFactor_nonneg hpre.scale.1 hpre.scale.2
  have hpowBeta0 : 0 ≤ power t AndersonAC.S45.beta := by
    unfold power
    exact (Real.rpow_pos_of_pos hpre.scale.1 _).le
  have hpowDelta2 : 0 ≤ power t (delta / 2) := by
    unfold power
    exact (Real.rpow_pos_of_pos hpre.scale.1 _).le
  have hpowKappa : 0 ≤ power t kappa := by
    unfold power
    exact (Real.rpow_pos_of_pos hpre.scale.1 _).le
  have hpowKappa2 : 0 ≤ power t (kappa / 2) := by
    unfold power
    exact (Real.rpow_pos_of_pos hpre.scale.1 _).le
  have hJmeanCoef : KJ * power t AndersonAC.S45.beta ≤ Kout * power t AndersonAC.S45.beta :=
    mul_le_mul_of_nonneg_right hJcoef hpowBeta0
  have hLmeanCoef' : C ^ 2 * KL * power t AndersonAC.S45.beta ≤
      Kout * power t AndersonAC.S45.beta :=
    mul_le_mul_of_nonneg_right hLmeanCoef hpowBeta0
  have hJpowCoef : KJ * power t (delta / 2) ≤ Kout * power t (delta / 2) :=
    mul_le_mul_of_nonneg_right hJcoef hpowDelta2
  have hLpowCoef : C ^ 3 * KL * power t (delta / 2) ≤ Kout * power t (delta / 2) :=
    mul_le_mul_of_nonneg_right hLsquareCoef hpowDelta2
  have hJjumpPow : (Real.sqrt KJ + 1) * power t (delta / 4) ≤
      Kout * power t (delta / 4) :=
    mul_le_mul_of_nonneg_right hJjumpCoef (by
      unfold power
      exact (Real.rpow_pos_of_pos hpre.scale.1 _).le)
  have hLjumpPow : (Real.sqrt (C ^ 3 * KL) + 1) * power t (delta / 4) ≤
      Kout * power t (delta / 4) :=
    mul_le_mul_of_nonneg_right hLjumpCoef (by
      unfold power
      exact (Real.rpow_pos_of_pos hpre.scale.1 _).le)
  have hLagMeanCoef : Klag ≤ Kout := hLagCoef
  have hLagJumpPow : (Klag + 1) * logFactor t * power t (delta / 2) ≤
      Kout * logFactor t * power t (delta / 2) := by
    have hfactor : 0 ≤ logFactor t * power t (delta / 2) :=
      mul_nonneg hlog0 hpowDelta2
    nlinarith [mul_le_mul_of_nonneg_right hLagJumpCoef hfactor]
  have hRowMeanPow : (Kfour + 1) * power t kappa ≤ Kout * power t kappa :=
    mul_le_mul_of_nonneg_right hFourCoef hpowKappa
  have hRowSquarePow : (Kfour + 1) * power t kappa ≤ Kout * power t kappa :=
    hRowMeanPow
  have hRowJumpPow : (Kfour + 1) * power t (kappa / 2) ≤
      Kout * power t (kappa / 2) :=
    mul_le_mul_of_nonneg_right hFourCoef hpowKappa2
  have hLagSquarePow : Klag * logFactor t ^ 2 * power t delta ≤
      Kout * logFactor t ^ 2 * power t delta := by
    have hfactor : 0 ≤ logFactor t ^ 2 * power t delta :=
      mul_nonneg (sq_nonneg _) (by
        unfold power
        exact (Real.rpow_pos_of_pos hpre.scale.1 _).le)
    nlinarith [mul_le_mul_of_nonneg_right hLagMeanCoef hfactor]
  refine {
    J_mean := hJmean.trans hJmeanCoef
    J_squares := ?_
    J_jump := ?_
    L_mean := hLmean.trans hLmeanCoef'
    L_square := ?_
    L_jump := ?_
    lag_mean := ?_
    lag_square := ?_
    lag_jump := ?_
    row_mean := ?_
    row_square := ?_
    row_jump := ?_ }
  · intro z hz
    rcases hJtable.1 z hz with ⟨h1, h2⟩
    exact ⟨h1.trans (table_smul_one_mono hJpowCoef), h2.trans (table_smul_one_mono hJpowCoef)⟩
  · intro x hx z hz
    exact (hJtable.2 x hx z hz).trans hJjumpPow
  · intro z hz
    exact (hLtable.1 z hz).trans (table_smul_one_mono hLpowCoef)
  · intro x hx z hz
    exact (hLtable.2 x hx z hz).trans hLjumpPow
  · intro i
    exact (hLagtable.1 i).trans (by
      have hfactor : 0 ≤ logFactor t *
          (power t (2 * AndersonAC.S45.beta) + Real.sqrt t) +
            logFactor t ^ 2 * power t (delta / 2) := by
        have hp : 0 ≤ power t (2 * AndersonAC.S45.beta) := by
          unfold power
          exact (Real.rpow_pos_of_pos hpre.scale.1 _).le
        exact add_nonneg (mul_nonneg hlog0 (add_nonneg hp (Real.sqrt_nonneg _)))
          (mul_nonneg (sq_nonneg _) hpowDelta2)
      exact (mul_le_mul_of_nonneg_right hLagMeanCoef hfactor))
  · intro z hz i
    exact (hLagtable.2.1 z hz i).trans hLagSquarePow
  · intro x hx z hz i
    exact (hLagtable.2.2 x hx z hz i).trans hLagJumpPow
  · intro i
    exact (hFourthtable.1 i).trans hRowMeanPow
  · intro z hz i
    exact (hFourthtable.2.1 z hz i).trans hRowSquarePow
  · intro x hx z hz i
    let zs : P → ℝ := fun y => if y = x then z else 0
    have hzs : ∀ y ∈ S, |zs y| ≤ radius t L v * Real.sqrt t := by
      intro y hy
      by_cases hxy : y = x
      · subst y
        simpa [zs] using hz
      · simp [zs, hxy]
        exact mul_nonneg hRad (Real.sqrt_nonneg _)
    have h := hFourthtable.2.2 zs hzs i x hx
    simpa [zs] using h.trans hRowJumpPow

end AndersonAC.AgentS45.Logarithmic
