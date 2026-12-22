module

public import General.Combine

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale-uniform logarithmic version of the four-family increment
estimate, with constants selected before the finite sets and the law.
The input envelope is quadratic in logFactor. The output costs at
most sixteen powers of logFactor. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open Anderson.LogLoss S45 Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

theorem aggregate_growth {C A G u : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hg : 0 ≤ G)
    (hu : 1 ≤ u) :
    Growth u 8 (aggregateCost C A (G*u)) (aggregateCost C A G) := by
  have two := Growth.fixed u (by norm_num : (0:ℝ) ≤ 2)
  have f {x : ℝ} (h : 0 ≤ x) := Growth.fixed u h
  have j := (matrixMean_growth hc ha hg hu).plus
    (two.times (matrixStack_growth ha hg hu) hu) hu
  have l := lap_growth hc ha hg hu
  have x := (f (sq_nonneg C)).times l hu
  have y := (f (by positivity : 0 ≤ C^3)).times l hu
  have b := lag_growth hc ha hg hu
  have z := (fourth_growth hc ha hg hu).plus (rowStack_growth ha hg hu) hu
  exact ((((two.plus j hu).plus x hu).plus y hu).plus b hu).plus z hu

theorem increments {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) :
    ∃ Z : ℝ, C ≤ Z ∧ ∃ t₀ > 0,
    ∀ (P H Ω : Type) [Fintype P] [Fintype H] [DecidableEq P] [DecidableEq H]
      [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (t v : ℝ) (s : State P) (Λplus W Wstar : Form P) (S cols : Finset P)
      (B : Matrix P H ℝ) (ξ : P → Ω → ℝ),
      t < t₀ → v ≤ t → t-v ≤ 4*t^2 →
      Prestate t C Λplus Wstar s → rowNorm (s.P t) ≤ C * logFactor t →
      (∀ x ∈ S, MomentLaw μ v (K * logFactor t^2) (ξ x)) →
      (∀ f, qform (s.D t) f ≤ C * W f) →
      (∀ y, W (B *ᵥ y) ≤ C * l2sq y) →
      (∀ y, neutral y → l2sq (Bᵀ *ᵥ y) ≤ C * Wstar y) →
      FamilyTable μ t (radius t (K * logFactor t^2) v) (Z * logFactor t^16) s S cols B ξ := by
  obtain ⟨A,hA,w,hw,hfacts⟩ := analyticPrestate_any C hC
  obtain ⟨u,hu,hs⟩ := Metric.mem_nhdsWithin_iff.mp (eventual_scales hC hA hK)
  let G := envelope C A * K
  let Z := max C (aggregateCost C A G)
  refine ⟨Z,le_max_left _ _,min u w,lt_min hu hw,?_⟩
  intro P H Ω _ _ _ _ _ μ _ t v s Λplus W Wstar S cols B ξ ht hv hd hp hn hm hD hB hdual
  obtain ⟨hsu,hsw⟩ := lt_min_iff.mp ht
  have ht0 := hp.scale.1
  have ht' : t ∈ Metric.ball (0:ℝ) u ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos ht0]; exact hsu,ht0⟩
  obtain ⟨hl,ha,hk,hcut,hguard⟩ := hs ht'
  have T : Inputs C A t (K * logFactor t^2) v s Λplus Wstar :=
    ⟨hC,hA,hp,hfacts P t s Λplus Wstar hsw hp,hl,ha,hv,hd,hk⟩
  refine T.combine hcut hguard hn μ S cols ξ hm W B hD hB hdual _ ?_
  have hlog := (at_small ht0 hp.scale.2.le).1
  have hg : 0 ≤ G := by unfold G envelope; positivity
  have hb := aggregate_growth (zero_le_one.trans hC) hA.le hg (one_le_pow₀ (n := 2) hlog)
  rw [← mul_assoc]
  refine hb.bound.trans ?_
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end AndersonAC.AgentS45.Logarithmic
