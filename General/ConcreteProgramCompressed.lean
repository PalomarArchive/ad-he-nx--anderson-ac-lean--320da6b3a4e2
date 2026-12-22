module

public import General.ConcreteProgramStretch
public import AndersonAC.AgentS6Budget.Compressed
public import AndersonAC.AgentS6Budget.FarField

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale-dependent budget compression.
Adapted from Yao Xu, AgentS6Budget/ConcentrationMargins.lean,
Compressed.lean and FarField.lean (Apache-2.0). The concentration
constant is exposed explicitly instead of existentially. The threshold
and the exponential rate for the remote tail are made uniform over
the support constant K. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Adaptive
open MeasureTheory ProbabilityTheory Filter Topology AndersonAC.S6
open AndersonAC.AgentS6 AndersonAC.AgentS6Budget
set_option maxHeartbeats 2400000

def rate (L W : ℝ) :=
  min (min (1 / (1024 * L ^ 2)) (1 / (8 * L)))
    (min (min (1 / (256 * L ^ 2 * W)) (1 / (8 * L * Real.sqrt W)))
      (min (1 / (64 * L ^ 2 * W ^ 2)) (1 / (8 * L * W))))

theorem rate_pos {L W : ℝ} (hL : 0 < L) (hW : 0 < W) : 0 < rate L W := by
  unfold rate
  positivity

theorem rate_slow {L W : ℝ → ℝ} (hL : Slow L) (hW : Slow W)
    (hl : ∀ t, 0 < L t) (hw : ∀ t, 0 < W t) :
    Slow (fun t => (rate (L t) (W t))⁻¹) := by
  unfold rate
  refine Slow.inv_min (Slow.inv_min ?_ ?_ ?_ ?_)
    (Slow.inv_min (Slow.inv_min ?_ ?_ ?_ ?_) (Slow.inv_min ?_ ?_ ?_ ?_) ?_ ?_) ?_ ?_
  all_goals first | (intro t; have := hl t; have := hw t; positivity) | simp only [one_div, inv_inv]
  · exact (Slow.const _).mul (hL.pow 2)
  · exact (Slow.const _).mul hL
  · exact ((Slow.const _).mul (hL.pow 2)).mul hW
  · exact ((Slow.const _).mul hL).mul hW.sqrt
  · exact ((Slow.const _).mul (hL.pow 2)).mul (hW.pow 2)
  · exact ((Slow.const _).mul hL).mul hW

theorem margins_with_rate (L W : ℝ) (hL : 0 < L) (hW : 0 < W) :
    ∃ b : ℝ, b = rate L W ∧ 0 < b ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → 1 ≤ heatLimit t →
      b * t ^ (-budgetConcentrationExponent) ≤
        min (((entryBudget t / 2) / 2) ^ 2 / (4 * (L ^ 2 * (16 * fourthCap t / t))))
          (((entryBudget t / 2) / 2) / (2 * (L * Real.sqrt (fourthCap t / t)))) ∧
      b * t ^ (-budgetConcentrationExponent) ≤
        min (((Real.sqrt (rowBudget t) / 2) / 2) ^ 2 /
          (4 * (L ^ 2 * (W * (4 * t ^ ((27 / 100) * AndersonAC.S6.delta))))))
          (((Real.sqrt (rowBudget t) / 2) / 2) / (2 * (L * Real.sqrt (W * Real.sqrt (fourthCap t))))) ∧
      b * t ^ (-budgetConcentrationExponent) ≤
        min (((Real.sqrt (frobeniusBudget t) / 2) / 2) ^ 2 /
          (4 * (L ^ 2 * ((heatLimit t : ℝ) * W ^ 2))))
          (((Real.sqrt (frobeniusBudget t) / 2) / 2) / (2 * (L * W))) := by
  let KEV : ℝ := 1 / (1024 * L ^ 2)
  let KEJ : ℝ := 1 / (8 * L)
  let KRV : ℝ := 1 / (256 * L ^ 2 * W)
  let KRJ : ℝ := 1 / (8 * L * Real.sqrt W)
  let KFV : ℝ := 1 / (64 * L ^ 2 * W ^ 2)
  let KFJ : ℝ := 1 / (8 * L * W)
  let b := min (min KEV KEJ) (min (min KRV KRJ) (min KFV KFJ))
  have hKEV : 0 < KEV := by dsimp [KEV]; positivity
  have hKEJ : 0 < KEJ := by dsimp [KEJ]; positivity
  have hKRV : 0 < KRV := by dsimp [KRV]; positivity
  have hKRJ : 0 < KRJ := by dsimp [KRJ]; positivity
  have hKFV : 0 < KFV := by dsimp [KFV]; positivity
  have hKFJ : 0 < KFJ := by dsimp [KFJ]; positivity
  refine ⟨b, rfl, lt_min (lt_min hKEV hKEJ) (lt_min (lt_min hKRV hKRJ) (lt_min hKFV hKFJ)), ?_⟩
  intro t ht ht1 hN
  have hbEV : b ≤ KEV := (min_le_left _ _).trans (min_le_left _ _)
  have hbEJ : b ≤ KEJ := (min_le_left _ _).trans (min_le_right _ _)
  have hbRV : b ≤ KRV := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hbRJ : b ≤ KRJ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hbFV : b ≤ KFV := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hbFJ : b ≤ KFJ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hlower : ∀ K a : ℝ, b ≤ K → 0 ≤ K → budgetConcentrationExponent ≤ a →
      b * t ^ (-budgetConcentrationExponent) ≤ K * t ^ (-a) := by
    intro K a hb hK ha
    exact (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht.le _)).trans
      (mul_le_mul_of_nonneg_left (rpow_anti ht ht1 (by linarith)) hK)
  refine ⟨le_min ?_ ?_, le_min ?_ ?_, le_min ?_ ?_⟩
  · rw [entry_variance_ratio ht hL]
    have h := hlower KEV ((16 / 100) * AndersonAC.S6.delta) hbEV hKEV.le
      (by unfold budgetConcentrationExponent AndersonAC.S6.delta; norm_num)
    simpa only [KEV, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_neg, neg_mul] using h
  · rw [entry_jump_ratio ht hL]
    have h := hlower KEJ ((8 / 100) * AndersonAC.S6.delta) hbEJ hKEJ.le
      (by unfold budgetConcentrationExponent AndersonAC.S6.delta; norm_num)
    simpa only [KEJ, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_neg, neg_mul] using h
  · rw [row_variance_ratio ht hL hW]
    have h := hlower KRV ((2 / 100) * AndersonAC.S6.delta) hbRV hKRV.le
      (by unfold budgetConcentrationExponent AndersonAC.S6.delta; norm_num)
    simpa only [KRV, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_neg, neg_mul] using h
  · apply le_trans (mul_le_mul_of_nonneg_right hbRJ (Real.rpow_nonneg ht.le _))
    simpa only [KRJ, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_neg, neg_mul] using row_jump_lower ht ht1 hL hW
  · rw [frobenius_variance_ratio ht hL hW hN]
    have h := hlower KFV ((1 / 100) * AndersonAC.S6.delta) hbFV hKFV.le
      (by unfold budgetConcentrationExponent AndersonAC.S6.delta; norm_num)
    simpa only [KFV, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_neg, neg_mul] using h
  · apply le_trans (mul_le_mul_of_nonneg_right hbFJ (Real.rpow_nonneg ht.le _))
    simpa only [KFJ, one_div, div_eq_mul_inv, mul_comm, one_mul, mul_neg, neg_mul] using frobenius_jump_lower ht hL hW hN

theorem compressed_with_rate (C c cConc : ℝ) (hC : 1 ≤ C) (hc : 0 < c) (hcConc : 0 < cConc) :
    ∃ b : ℝ, b = rate (4*C) (C/c) ∧ 0 < b ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (core : Finset (Fin n)) (t : ℝ) (r : Ω → Fin n → ℂ)
      (g0 : Ω → Matrix (Fin n) (Fin n) ℂ) (order : Fin n ≃ Fin (Fintype.card (Fin n)))
      (q : StoppedTrial (Ω := Ω) core t r g0 order) (d : ℕ) (K Cloc : ℝ)
      (dist : Fin n → Fin n → ℝ) (collapsed : ℕ → Ω → Fin n → Fin n → ℝ) (ell : ℝ)
      (Q : Finset (Fin n)),
      0 < t → t ≤ 1 → 1 ≤ heatLimit t → K ≤ C → AndersonAC.L64.Small t C →
      (∀ ω i, c ≤ (r ω i).im) →
      (∀ ω i, fourthRow (scaledInverse t (g0 ω)) i ≤ (4 / 5) * fourthCap t) →
      (∀ k ω, k < q.stop ω → HeatPrestate t C
        (fun i : {i // i ∈ (q.state k ω).active} => r ω i) (trialInverse t (r ω) (q.state k ω))) →
      TrialLocalInput q μ d c K Cloc dist collapsed ell →
      (∀ k ω, k < q.stop ω → distanceToCore dist core (q.pivot k ω) < ell / 2) →
      VectorConcentrationInput μ q.history cConc →
      (80 * C ^ 5 * t ^ ((21 / 100) * AndersonAC.S6.delta) ≤ 1 / 4) →
      (40 * C ^ 5 * Real.sqrt (C / c) * t ^ ((14 / 100) * AndersonAC.S6.delta) ≤ 1 / 4) →
      (20 * C ^ 5 * (C / c) * t ^ ((135 / 1000) * AndersonAC.S6.delta) ≤ 1 / 4) →
      ∃ G : Set Ω, MeasurableSet G ∧
        (∀ ω, ω ∉ G →
          (∀ i ∈ Q, ∀ j ∈ Q, ‖scaledInverse t ((q.state (q.stop ω) ω).hatG - g0 ω) i j‖ ≤
            Real.sqrt t * entryBudget t / 2) ∧
          (∀ i ∈ Q, ‖packVector (fun j : {j // j ∈ Q} =>
            scaledInverse t ((q.state (q.stop ω) ω).hatG - g0 ω) i j)‖ ≤ Real.sqrt (rowBudget t) / 2) ∧
          ‖packVector (fun ij : {i // i ∈ Q} × {j // j ∈ Q} =>
            scaledInverse t ((q.state (q.stop ω) ω).hatG - g0 ω) ij.1 ij.2)‖ ≤ Real.sqrt (frobeniusBudget t) / 2) ∧
        (∀ᵐ ω ∂μ, conditionalProbability μ (q.history 0) G ω ≤
          (8 * (Q.card : ℝ) ^ 2 + 2 * Q.card + 2) *
            Real.exp (-cConc * b * t ^ (-budgetConcentrationExponent))) := by
  classical
  let L : ℝ := 4 * C
  let W : ℝ := C / c
  have hC0 : 0 < C := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨b, he, hb, hmargin⟩ := margins_with_rate L W hL hW
  refine ⟨b, he, hb, ?_⟩
  intro Ω _ μ _ n core t r g0 order q d K Cloc dist collapsed ell Q ht ht1 hN hKC hsmall
    hr hstart hpre hlocal hpiv hconc hbe hbr hbf
  let N := heatLimit t
  let u := heatColumn q
  let A := runningCoefficient q
  let M : ℝ := 20 * C ^ 5 * Real.sqrt t * t ^ betaW
  let T : ℝ := Real.exp (-cConc * b * t ^ (-budgetConcentrationExponent))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < heatLimit t)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hH : 0 < fourthCap t := Real.rpow_pos_of_pos ht _
  have hrow : 0 < rowBudget t := Real.rpow_pos_of_pos ht _
  have hfrob : 0 < frobeniusBudget t := by unfold frobeniusBudget; positivity
  have hri : ∀ ω i, 0 < (r ω i).im := fun ω i => hc.trans_le (hr ω i)
  have hcoef := runningCoefficient_bounds μ q d c K Cloc C dist collapsed ell hlocal hC hKC hsmall hpre hpiv
  have hfourth : ∀ k ω i, ‖u k ω i‖ ^ 4 ≤ fourthCap t := heatColumn_fourth_le q ht C hpre
  have hmass : ∀ k ω, ∑ i, ‖u k ω i‖ ^ 2 ≤ W := heatColumn_square_sum_le q ht c C hc hC0.le hr hpre
  have h4time : ∀ ω i, ∑ k ∈ Finset.range N, ‖u k ω i‖ ^ 4 ≤ 16 * fourthCap t :=
    heatColumn_fourth_sum_le q ht ht1 hstart
  have h2time : ∀ ω i, ∑ k ∈ Finset.range N, ‖u k ω i‖ ^ 2 ≤ 4 * t ^ ((27 / 100) * AndersonAC.S6.delta) :=
    heatColumn_square_time_sum_le q ht ht1 hstart
  have hmeans := bias_below_quarter C W hC0.le hW.le ht hbe hbr hbf
  have hratios := hmargin t ht ht1 hN
  have htransfer : ∀ (D : ℕ) (S : Set Ω) (m : ℝ),
      (∀ᵐ ω ∂μ, conditionalProbability μ (q.history 0) S ω ≤
        2 * (D + 1) * Real.exp (-cConc * m)) →
      b * t ^ (-budgetConcentrationExponent) ≤ m →
      ∀ᵐ ω ∂μ, conditionalProbability μ (q.history 0) S ω ≤ 2 * (D + 1) * T := by
    intro D S m h hm
    have hexp : Real.exp (-cConc * m) ≤ T := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hm hcConc.le
      nlinarith
    exact h.mono fun ω hω => hω.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  let EE : Fin n → Fin n → Set Ω := fun i j => streamEvent N (entryBudget t / 2)
    (fun k ω => A k ω • entryVector u t i j k ω)
  let ER : Fin n → Set Ω := fun i => streamEvent N (Real.sqrt (rowBudget t) / 2)
    (fun k ω => A k ω • rowVector u Q i k ω)
  let EF : Set Ω := streamEvent N (Real.sqrt (frobeniusBudget t) / 2)
    (fun k ω => A k ω • matrixVector u Q k ω)
  have hpE : ∀ i j, ∀ᵐ ω ∂μ, conditionalProbability μ (q.history 0) (EE i j) ω ≤ 4 * T := by
    intro i j
    have hU := entryVector_bounds u ht N (fourthCap t) hfourth h4time i j
    have h := scalar_vector_tail_of_squares μ q.history cConc hconc (Fintype.card Unit) N A
      (entryVector u t i j) L M (16 * fourthCap t / t) (Real.sqrt (fourthCap t / t)) (entryBudget t / 2)
      hL hM (by positivity) (by positivity) (by unfold entryBudget; positivity)
      (runningCoefficient_adapted q) (entryVector_adapted q.history u (heatColumn_adapted q) t i j)
      hcoef.1 hU.1 hcoef.2 hU.2 hmeans.1
    have h' := htransfer (Fintype.card Unit) (EE i j) _ h hratios.1
    norm_num only [Fintype.card_unit, Nat.cast_one, one_add_one_eq_two, show (2 : ℝ) * 2 = 4 by norm_num] at h'
    exact h'
  have hpR : ∀ i, ∀ᵐ ω ∂μ, conditionalProbability μ (q.history 0) (ER i) ω ≤
      2 * ((Q.card : ℝ) + 1) * T := by
    intro i
    have hU := rowVector_bounds u Q N (fourthCap t) W (4 * t ^ ((27 / 100) * AndersonAC.S6.delta)) hW.le hfourth hmass h2time i
    have h := scalar_vector_tail_of_squares μ q.history cConc hconc (Fintype.card {i // i ∈ Q}) N A
      (rowVector u Q i) L M (W * (4 * t ^ ((27 / 100) * AndersonAC.S6.delta))) (Real.sqrt (W * Real.sqrt (fourthCap t)))
      (Real.sqrt (rowBudget t) / 2) hL hM (by positivity) (by positivity) (by positivity)
      (runningCoefficient_adapted q) (rowVector_adapted q.history u (heatColumn_adapted q) Q i)
      hcoef.1 hU.1 hcoef.2 hU.2 hmeans.2.1
    have h' := htransfer (Fintype.card {i // i ∈ Q}) (ER i) _ h hratios.2.1
    simpa only [Fintype.card_coe] using h'
  have hpF : ∀ᵐ ω ∂μ, conditionalProbability μ (q.history 0) EF ω ≤
      2 * ((Q.card : ℝ) ^ 2 + 1) * T := by
    have hU := matrixVector_bounds u Q N W hmass
    have h := scalar_vector_tail_of_squares μ q.history cConc hconc
      (Fintype.card ({i // i ∈ Q} × {j // j ∈ Q})) N A (matrixVector u Q) L M ((N : ℝ) * W ^ 2) W
      (Real.sqrt (frobeniusBudget t) / 2) hL hM (by positivity) hW (by positivity)
      (runningCoefficient_adapted q) (matrixVector_adapted q.history u (heatColumn_adapted q) Q)
      hcoef.1 hU.1 hcoef.2 hU.2 hmeans.2.2
    have h' := htransfer (Fintype.card ({i // i ∈ Q} × {j // j ∈ Q})) EF _ h hratios.2.2
    simpa only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, pow_two] using h'
  let I := ({i // i ∈ Q} × {j // j ∈ Q}) ⊕ ({i // i ∈ Q} ⊕ Unit)
  let E : I → Set Ω := fun z => match z with
    | .inl ij => EE ij.1 ij.2
    | .inr (.inl i) => ER i
    | .inr (.inr _) => EF
  let p : I → ℝ := fun z => match z with
    | .inl _ => 4
    | .inr (.inl _) => 2 * ((Q.card : ℝ) + 1)
    | .inr (.inr _) => 2 * ((Q.card : ℝ) ^ 2 + 1)
  let G := ⋃ z : I, E z
  have hEm : ∀ z, MeasurableSet (E z) := by
    intro z
    rcases z with ij | z
    · exact streamEvent_measurable _ _ _ (fun k =>
        ((runningCoefficient_adapted q k).mono (q.history.le _)).smul
          ((entryVector_adapted q.history u (heatColumn_adapted q) t ij.1 ij.2 k).mono (q.history.le _)))
    · rcases z with i | _
      · exact streamEvent_measurable _ _ _ (fun k =>
          ((runningCoefficient_adapted q k).mono (q.history.le _)).smul
            ((rowVector_adapted q.history u (heatColumn_adapted q) Q i k).mono (q.history.le _)))
      · exact streamEvent_measurable _ _ _ (fun k =>
          ((runningCoefficient_adapted q k).mono (q.history.le _)).smul
            ((matrixVector_adapted q.history u (heatColumn_adapted q) Q k).mono (q.history.le _)))
  refine ⟨G, MeasurableSet.iUnion hEm, ?_, ?_⟩
  · intro ω hω
    have hz : ∀ z : I, ω ∉ E z := fun z h => hω (Set.mem_iUnion.mpr ⟨z, h⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj
      have hnot : ¬ entryBudget t / 2 < ‖∑ k ∈ Finset.range N, A k ω • entryVector u t i j k ω‖ :=
        fun h => hz (.inl (⟨i, hi⟩, ⟨j, hj⟩)) ⟨N, le_rfl, h⟩
      rw [stop_entryVector_norm q ht ω (hri ω) i j] at hnot
      calc
        _ = Real.sqrt t * ‖(q.state (q.stop ω) ω).hatG i j - g0 ω i j‖ := by
          simp [scaledInverse, Matrix.sub_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
        _ ≤ Real.sqrt t * (entryBudget t / 2) := mul_le_mul_of_nonneg_left (not_lt.mp hnot) (Real.sqrt_nonneg t)
        _ = _ := by ring
    · intro i hi
      have hnot : ¬ Real.sqrt (rowBudget t) / 2 < ‖∑ k ∈ Finset.range N, A k ω • rowVector u Q i k ω‖ :=
        fun h => hz (.inr (.inl ⟨i, hi⟩)) ⟨N, le_rfl, h⟩
      rw [← stop_rowVector_eq_sum q ht ω (hri ω) Q i] at hnot
      exact not_lt.mp hnot
    · have hnot : ¬ Real.sqrt (frobeniusBudget t) / 2 < ‖∑ k ∈ Finset.range N, A k ω • matrixVector u Q k ω‖ :=
        fun h => hz (.inr (.inr ())) ⟨N, le_rfl, h⟩
      rw [← stop_matrixVector_eq_sum q ht ω (hri ω) Q] at hnot
      exact not_lt.mp hnot
  · have hp : ∀ z : I, ∀ᵐ ω ∂μ, conditionalProbability μ (q.history 0) (E z) ω ≤ p z * T := by
      intro z
      rcases z with ij | z
      · exact hpE ij.1 ij.2
      · rcases z with i | _
        · exact hpR i
        · exact hpF
    have hpall := ae_all_iff.mpr hp
    have hsum := condProb_iUnion_le μ q.history 0 E hEm
    have hcount : ∑ z : I, p z = 8 * (Q.card : ℝ) ^ 2 + 2 * Q.card + 2 := by
      simp only [I, p, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_coe, Fintype.card_unit, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_one, one_mul]
      ring
    filter_upwards [hsum, hpall] with ω hsum hp
    calc
      conditionalProbability μ (q.history 0) G ω ≤ ∑ z : I, conditionalProbability μ (q.history 0) (E z) ω := hsum
      _ ≤ ∑ z : I, p z * T := Finset.sum_le_sum fun z _ => hp z
      _ = _ := by rw [← Finset.sum_mul, hcount]

theorem far_mass_uniform (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C c' t0 : ℝ, 0 < C ∧ 0 < c' ∧ 0 < t0 ∧
    ∀ (K : ℝ), 1 ≤ K → ∀ {Ω : Type} [MeasurableSpace Ω] (n : ℕ) (core : Finset (Fin n))
      (t : ℝ) (r : Ω → Fin n → ℂ) (g0 : Ω → Matrix (Fin n) (Fin n) ℂ)
      (order : Fin n ≃ Fin (Fintype.card (Fin n)))
      (q : StoppedTrial (Ω := Ω) core t r g0 order)
      (μ : Measure Ω) (Cloc : ℝ) (dist : Fin n → Fin n → ℝ)
      (collapsed : ℕ → Ω → Fin n → Fin n → ℝ) (ell : ℝ),
      0 < t → t ≤ 1 / 4 → t < t0 → core.Nonempty →
      TrialLocalInput q μ d c K Cloc dist collapsed ell →
      (∀ k ω, k < q.stop ω → distanceToCore dist core (q.pivot k ω) < ell / 2) →
      ∀ k ω, ∑ i ∈ Finset.univ \ monitoringRegion dist core t ell,
        ‖heatColumn q k ω i‖ ^ 2 ≤
        C * K ^ 3 / t * t ^ (-(d : ℝ)) * Real.exp (-c' * t ^ (-4 : ℤ)) := by
  obtain ⟨C, c', t0, hC, hc', ht0, hfar⟩ := far_tail d c hc
  refine ⟨C, c', t0, hC, hc', ht0, ?_⟩
  intro K hK Ω _ n core t r g0 order q μ Cloc dist collapsed ell ht ht4 htt hcore hloc hpiv k ω
  classical
  by_cases hk : k < q.stop ω
  · let x := q.pivot k ω
    have hx := (q.heat k ω hk).choose
    have hprior : ∀ j < k, distanceToCore dist core (q.pivot j ω) < ell / 2 :=
      fun j hj => hpiv j ω (hj.trans hk)
    have hdecay : ∀ i, ‖heatColumn q k ω i‖ ≤
        K / Real.sqrt t * Real.exp (-c * t * collapsed k ω i x) := by
      intro i
      by_cases hi : ω ∈ survivorEvent q k i
      · have hia := AndersonAC.AgentS6Budget.active_antitone q ω (by omega : k ≤ k + 1) (by omega)
          ((mem_survivorEvent q k ω i).mp hi).2
        rw [heatColumn, Set.indicator_of_mem hi]
        have he : scaledInverse t (q.state k ω).hatG i x =
            scaledInverse t (trialInverse t (r ω) (q.state k ω)) ⟨i, hia⟩ ⟨x, hx⟩ := by
          simp only [scaledInverse, Matrix.smul_apply]
          rw [hatG_eq_trialInverse q k ω hk.le ⟨i, hia⟩ ⟨x, hx⟩]
        rw [he]
        exact hloc.resolvent_decay k ω hk hprior ⟨i, hia⟩ ⟨x, hx⟩
      · simp only [heatColumn, Set.indicator_of_notMem hi, norm_zero]
        exact mul_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    have hquarter : ∀ i, t ^ (-5 : ℤ) ≤ dist i x → dist i x / 4 ≤ collapsed k ω i x :=
      fun i hi => collapsed_quarter ht ht4 hi (hloc.metric k ω hk.le hprior i x)
    have hshell : ∀ m : ℕ,
        ((Finset.univ.filter (fun i => (m : ℝ) ≤ dist i x ∧ dist i x < m + 1)).card : ℝ) ≤
        K * (1 + (m : ℝ)) ^ (d - 1) := by
      intro m
      simpa only [hloc.dist_symm _ x] using hloc.shells x m
    have htail := hfar t ht htt (fun i => dist i x) (fun i => collapsed k ω i x)
      (heatColumn q k ω) K K (by linarith) hshell hdecay hquarter
    have hsub : Finset.univ \ monitoringRegion dist core t ell ⊆
        Finset.univ.filter (fun i => t ^ (-5 : ℤ) + 1 ≤ dist i x) := by
      intro i hi
      have hi' : ell / 2 + t ^ (-5 : ℤ) + 1 < distanceToCore dist core i := by
        simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, monitoringRegion,
          Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hi
      have htri := distanceToCore_triangle dist core hcore hloc.dist_triangle i x
      have hpx := hpiv k ω hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)).trans
      (by convert htail using 1 <;> ring)
  · simp only [heatColumn_eq_zero_of_not_running q k ω hk, norm_zero,
      zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    positivity

end Anderson.Scheduling.Schedule.Replay.Adaptive
