module

public import General.ConcreteProgramLeverage
public import AndersonAC.AgentS6Row.Proof
public import AndersonAC.AgentS6.RowBias

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale dependent row estimates for the leverage cap.
Adapted from Yao Xu, AgentS6Row/Scales.lean, AgentS6Row/Proof.lean
and AgentS6/RowBias.lean (Apache-2.0). Each of the seven powers in
the accumulated bias has strictly positive exponent, so it absorbs
the product of the moment and jump constants. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Adaptive
open MeasureTheory Filter Topology AndersonAC.S6
open AndersonAC.AgentS6 AndersonAC.AgentS6Row
open AndersonAC.L64 (Small KPhi)
set_option maxHeartbeats 2400000

def rowCost (K c : ℝ) := rowBiasConstant K c + jumpConstant K c + 1

theorem rowCost_pos {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) : 0 < rowCost K c := by
  unfold rowCost
  linarith [rowBiasConstant_pos hK hc, jumpConstant_nonneg hK hc]

theorem rowCost_slow {K : ℝ → ℝ} (h : Slow K) (c : ℝ) : Slow (fun t => rowCost (K t) c) := by
  have b := (Slow.const 4).mul h
  have x := (Slow.const 4).mul ((Slow.const 1).add ((Slow.const 2).mul b))
  have y := (Slow.const 4).mul (h.kphi c).sqrt
  have hr : Slow (fun t => remainderConstant (K t) c) :=
    ((((Slow.const 2).mul b).mul (x.add (Slow.const 2))).mul y).add
      (((Slow.const 2).mul (y.pow 2)).mul (x.pow 2))
  have hm := h.add h.k1
  have hv := ((Slow.const 2).mul h).div c
  have h₁ := (hr.add (Slow.const 4)).add ((Slow.const 36).mul h.k2)
  have h₂ := (h₁.add ((Slow.const 16).mul hv)).add ((Slow.const 8).mul hm)
  have hb : Slow (fun t => rowBiasConstant (K t) c) :=
    (h₂.add (((Slow.const 32).mul hm).div c)).add (Slow.const 1)
  have u := h.div c
  have h₃ := ((Slow.const 8).mul b).add (((Slow.const 4).mul (b.pow 2)).mul u)
  have hj : Slow (fun t => jumpConstant (K t) c) :=
    h₃.add (((Slow.const 16).mul ((Slow.const 1).add ((b.pow 2).mul u))).mul y)
  exact (hb.add hj).add (Slow.const 1)

theorem row_scales (d : ℕ) {X : ℝ → ℝ} (c : ℝ) (hX : ∀ t, 0 ≤ X t) (hs : Slow X) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Small t (X t) ∧
      leverageScale t / Real.sqrt t ≤ 1 ∧
      Real.sqrt (fourthCap t) ≤ leverageScale t / Real.sqrt t ∧
      Real.sqrt t ≤ t ^ betaW ∧
      X t / c * (t ^ betaW + 2 * coreCap d t * Real.sqrt (fourthCap t)) ≤ 1 ∧
      16 * KPhi (X t) c * (leverageScale t)^2 / t ≤ 1 / 4 := by
  have hν := nu_le_one_hundredth d
  have hsmall := ((Slow.const 4).mul (hs.pow 2)).absorb
    (show (0:ℝ) < 1/2 by norm_num) zero_lt_one
  have h₁ := (hs.div c) _ (show 0 < betaW by norm_num [betaW,AndersonAC.S6.delta])
  have h₂ := ((hs.div c).mul (Slow.const 2)) _
    (show 0 < (1+AndersonAC.S6.delta)/2 - nu d by unfold AndersonAC.S6.delta; linarith)
  have hvn := (h₁.add h₂).eventually (Iic_mem_nhds (show (0:ℝ)+0 < 1 by norm_num))
  have hfro := ((Slow.const 16).mul (hs.kphi c)).absorb
    (show 0 < 1 + 2*e0 by norm_num [e0,AndersonAC.S6.delta]) (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [hsmall,hvn,hfro,Ioo_mem_nhdsGT zero_lt_one] with t hsmall hvn hfro ht
  obtain ⟨ht0,ht1⟩ := ht
  refine ⟨⟨ht0,ht1.le,hX t,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact hsmall
  · rw [scale_ratio t ht0]
    exact Real.rpow_le_one ht0.le ht1.le (by norm_num [e0, AndersonAC.S6.delta])
  · rw [sqrt_fourthCap t ht0, scale_ratio t ht0]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by norm_num [e0, AndersonAC.S6.delta])
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by norm_num [betaW, AndersonAC.S6.delta])
  · rw [mul_assoc 2,core_fourth_ratio d t ht0,mul_add,← mul_assoc (X t / c)]
    exact hvn
  · rw [mul_div_assoc,scale_squared_ratio t ht0]
    exact hfro

theorem row_bounds (d : ℕ) (c Cloc : ℝ) (hc : 0 < c)
    {X : ℝ → ℝ} (hX : ∀ t, 0 ≤ X t) (hs : Slow X) :
    ∃ t0 > 0,
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (core : Finset (Fin n)) (t : ℝ) (r : Ω → Fin n → ℂ)
      (g0 : Ω → Matrix (Fin n) (Fin n) ℂ) (order : Fin n ≃ Fin (Fintype.card (Fin n)))
      (q : StoppedTrial (Ω := Ω) core t r g0 order)
      (dist : Fin n → Fin n → ℝ) (collapsed : ℕ → Ω → Fin n → Fin n → ℝ) (ell : ℝ),
    0 < t → t < t0 → (core.card : ℝ) ≤ coreCap d t → (∀ ω, BroadBounds c (X t) (r ω)) →
    TrialLocalInput q μ d c (X t) Cloc dist collapsed ell →
    (∀ k ω, k < q.stop ω → distanceToCore dist core (q.pivot k ω) < ell / 2) →
    (∀ k ω, k < q.stop ω → HeatPrestate t (X t)
      (fun i : {i // i ∈ (q.state k ω).active} => r ω i) (trialInverse t (r ω) (q.state k ω))) →
    ∀ k i, (∀ᵐ ω ∂μ, k < q.stop ω →
      |μ[(fun ω => recordedLeverageIncrement q k ω i) | q.history k] ω| ≤
        oneRowBias d t (rowCost (X t) c) ‖heatV q k ω i‖) ∧
      (∀ ω, k < q.stop ω → |recordedLeverageIncrement q k ω i| ≤
        oneRowJump t (rowCost (X t) c) ‖heatV q k ω i‖) := by
  obtain ⟨t0,ht0,hsub⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp (row_scales d c hX hs)
  refine ⟨t0,ht0,?_⟩
  intro Ω _ μ _ n core t r g0 order q dist collapsed ell ht htt hcard hr hlocal hloc hpre k i
  let K := X t
  have hK0 : 0 ≤ K := hX t
  let LB := rowBiasConstant K c
  let LJ := jumpConstant K c
  let L := LB + LJ + 1
  have hLB : 0 < LB := rowBiasConstant_pos hK0 hc
  have hLJ : 0 ≤ LJ := jumpConstant_nonneg hK0 hc
  have hL : 0 < L := by dsimp [L]; linarith
  have hLBle : LB ≤ L := by dsimp [L]; linarith
  have hLJle : LJ ≤ L := by dsimp [L]; linarith
  obtain ⟨hs, hvl, hfourth, hsθ, hvnsmall, hfrosmall⟩ := hsub (show t ∈ Set.Ioo 0 t0 from ⟨ht,htt⟩)
  have hl : 0 < leverageScale t := Real.rpow_pos_of_pos ht _
  have hε : 0 ≤ epsilonScale d t := by unfold epsilonScale coreCap; positivity
  have hbias := recorded_bias_bound q μ d K c Cloc hK0 hc hs hsθ hvnsmall hfrosmall hcard
    dist collapsed ell hlocal hr hloc hpre k i
  refine ⟨?_, ?_⟩
  · filter_upwards [hbias] with ω hb hk
    refine (hb hk).trans ?_
    unfold oneRowBias
    have hterms : 0 ≤ Real.sqrt t * t ^ betaW * ‖heatV q k ω i‖ + ‖heatV q k ω i‖ ^ 2 +
        leverageScale t * epsilonScale d t + leverageScale t * ‖heatV q k ω i‖ / Real.sqrt t +
          (leverageScale t) ^ 2 / t := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLBle hl.le) hterms
  · intro ω hk
    have hξ := hlocal.residual_bound k ω hk (hloc k ω hk)
    have hjump := recorded_jump_bound q d K c hK0 hc hs hvl hfourth hvnsmall hfrosmall hcard
      k ω i hk (hr ω) (hpre k ω hk) hξ
    refine hjump.trans ?_
    unfold oneRowJump
    have hterms : 0 ≤ ‖heatV q k ω i‖ + leverageScale t / Real.sqrt t := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLJle hl.le) hterms

end Anderson.Scheduling.Schedule.Replay.Adaptive
