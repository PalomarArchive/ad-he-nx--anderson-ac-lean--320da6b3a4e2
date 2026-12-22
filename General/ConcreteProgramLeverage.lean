module

public import General.ConcreteProgramModes
public import AndersonAC.AgentS6Lev2.Final

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Adaptive leverage drift with scale-dependent residual support.
Adapted from Yao Xu, AgentS6Lev2/Law.lean and Final.lean (Apache-2.0).
The prestate and location estimates use the fixed physical damping
bounds. The regular conditional residual law uses the larger support
bound, which is absorbed by the four strict exponent margins. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Adaptive
open MeasureTheory ProbabilityTheory Filter Topology AndersonAC.S6
open AndersonAC.AgentS6 AndersonAC.AgentS6Lev2 CT
set_option maxHeartbeats 2200000

theorem widenPrestate {I : Type} [Fintype I] [DecidableEq I] {t K L : ℝ} {a : I → ℂ}
    {G : Matrix I I ℂ} (ht : 0 < t) (h : HeatPrestate t K a G) (hl : K ≤ L) :
    HeatPrestate t L a G :=
  ⟨fun i => (h.1 i).trans hl,
    fun i => (h.2.1 i).trans (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg ht.le _)),h.2.2⟩

theorem widenBroad {I : Type} {c K L : ℝ} {a : I → ℂ}
    (h : BroadBounds c K a) (hl : K ≤ L) : BroadBounds c L a :=
  ⟨h.1,fun i => ⟨(h.2 i).1.trans hl,(h.2 i).2.1,(h.2 i).2.2.trans hl⟩⟩

theorem conditional_slow (d : ℕ) (hd : 3 ≤ d) (c : ℝ) (L : ℝ → ℝ) (hc : 0 < c)
    (hK : ∀ t, 1 ≤ L t) (hs : Slow L) (e : ℝ) (he : 0 < e) :
    ∃ t0 > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {n : ℕ} {core : Finset (Fin n)} {t : ℝ}
      {r : Ω → Fin n → ℂ} {g0 : Ω → Matrix (Fin n) (Fin n) ℂ}
      {order : Fin n ≃ Fin (Fintype.card (Fin n))}
      (q : StoppedTrial (Ω := Ω) core t r g0 order) (Cloc : ℝ)
      (dist : Fin n → Fin n → ℝ) (collapsed : ℕ → Ω → Fin n → Fin n → ℝ) (ell : ℝ),
      0 < t → t < t0 → (core.card : ℝ) ≤ coreCap d t →
      (∀ ω, BroadBounds c (L t) (r ω)) →
      (∀ k ω, k < q.stop ω → HeatPrestate t (3 * L t + 1)
        (fun i : (q.state k ω).active => r ω i) (trialInverse t (r ω) (q.state k ω))) →
      TrialLocalInput q μ d c (L t) Cloc dist collapsed ell →
      (∀ k ω, k < q.stop ω → distanceToCore dist core (q.pivot k ω) < ell / 2) →
      ∀ k, ∀ᵐ ω ∂μ, ∀ hk : k < q.stop ω,
        ∃ hx : q.pivot k ω ∈ (q.state k ω).active,
          |∫ y, l64Delta false (q.state k ω).M t
            (fun i : (q.state k ω).active => r ω i) (actCore (q.state k ω))
            ⟨q.pivot k ω, hx⟩ (q.ridge k ω) y ∂residualLaw μ q k ω| ≤
              e * maxWeight (preW q k ω) ∧
          (∫ y, l64Delta true (q.state k ω).M t
            (fun i : (q.state k ω).active => r ω i) (actCore (q.state k ω))
            ⟨q.pivot k ω, hx⟩ (q.ridge k ω) y ∂residualLaw μ q k ω) ≤
              -(1 - e) * (maxWeight (preW q k ω)) ^ 2 := by
  obtain ⟨hν0, hν1, he0, he1, hβ0, hβ1, -⟩ := parameter_margins d hd
  obtain ⟨t0, ht0, hL64⟩ := leverage_drift_slow (((Slow.const 3).mul hs).add (Slow.const 1))
    hc hν0 hν1 he0 he1 hβ0 hβ1 e he
  refine ⟨t0, ht0, ?_⟩
  intro Ω _ μ _ n core t r g0 order q Cloc dist collapsed ell ht htt hcard hb hpre hlocal hloc k
  let K := L t
  have hK0 : 1 ≤ K := hK t
  have hmean : ∀ᵐ ω ∂μ, k < q.stop ω → μ[q.residual k | q.history k] ω = 0 := by
    filter_upwards [hlocal.residual_mean k] with ω hω hk
    exact hω hk (hloc k ω hk)
  obtain ⟨η, hηm, hη⟩ := hlocal.residual_variance k
  have hsecond : ∀ᵐ ω ∂μ, k < q.stop ω →
      μ[(fun ω => (q.residual k ω) ^ 2) | q.history k] ω = t - η ω := by
    filter_upwards [hη] with ω hω hk
    exact (hω hk (hloc k ω hk)).2.2
  have hmoment := condDistrib_moments_of_condExp μ (q.history k) (q.residual k)
    {ω | k < q.stop ω} (q.history.le k) (hlocal.residual_integrable k)
    (hlocal.residual_square_integrable k) t η hmean hsecond
  have hbound := condDistrib_bound_on_event μ (q.history k) (q.residual k)
    {ω | k < q.stop ω} (q.history.le k) (running_measurableSet q k)
    ((q.residual_revealed k).measurable.mono (q.history.le (k + 1)) le_rfl)
    (K * Real.sqrt t) (fun ω hk => hlocal.residual_bound k ω hk (hloc k ω hk))
  filter_upwards [hmoment, hbound, hη] with ω hm hboundω hηω hk
  obtain ⟨hx, hxcore, -⟩ := q.heat k ω hk
  let κ := residualLaw μ q k ω
  haveI : IsProbabilityMeasure κ := by
    dsimp only [κ, residualLaw]
    infer_instance
  have hKC : K ≤ 3 * K + 1 := by linarith
  have hp : ∀ i : (q.state k ω).active, c ≤ (r ω i).im ∧ (r ω i).im ≤ 3 * K + 1 :=
    fun i => ⟨((hb ω).2 i).2.1, ((hb ω).2 i).2.2.trans hKC⟩
  have hpreω := hpre k ω hk
  have hxB : (⟨q.pivot k ω, hx⟩ : (q.state k ω).active) ∉ actCore (q.state k ω) :=
    fun h => hxcore (mem_actCore_iff.mp h)
  have hpiv : AndersonAC.L64.preLev (q.state k ω).M t
      (fun i : (q.state k ω).active => r ω i) (actCore (q.state k ω)) (q.ridge k ω)
      ⟨q.pivot k ω, hx⟩ = maxWeight (preW q k ω) := by
    rw [AndersonAC.L64.preLev, ← preInverse_eq,
      preLev_eq (t := t) (q.state k ω) (r ω) (q.ridge k ω) ⟨q.pivot k ω, hx⟩ hxcore]
    exact q.pivot_max k ω hk
  have hmax : ∀ i ∈ (actCore (q.state k ω))ᶜ,
      AndersonAC.L64.preLev (q.state k ω).M t
        (fun i : (q.state k ω).active => r ω i) (actCore (q.state k ω)) (q.ridge k ω) i ≤
      AndersonAC.L64.preLev (q.state k ω).M t
        (fun i : (q.state k ω).active => r ω i) (actCore (q.state k ω)) (q.ridge k ω)
        ⟨q.pivot k ω, hx⟩ := by
    intro i hi
    have hicore : (i : Fin n) ∉ core :=
      fun h => (Finset.mem_compl.mp hi) (mem_actCore_iff.mpr h)
    rw [hpiv, AndersonAC.L64.preLev, ← preInverse_eq,
      preLev_eq (t := t) (q.state k ω) (r ω) (q.ridge k ω) i hicore]
    exact le_maxWeight _ i.val
  have hηbounds := hηω hk (hloc k ω hk)
  have hout := hL64 t ht htt (q.state k ω).M
    (fun i : (q.state k ω).active => r ω i) (actCore (q.state k ω))
    ⟨q.pivot k ω, hx⟩ (q.ridge k ω) κ id (η ω)
    (q.state k ω).symmetric
    (by simpa only [preInverse_eq] using hpreω.1) hp
    (by simpa only [preInverse_eq] using hpreω.2.1)
    (by simpa only [preInverse_eq, fourthRow, fourthCap, scaledInverse, Matrix.smul_apply, smul_eq_mul]
      using hpreω.2.2)
    (by simpa only [actCore_card, coreCap] using hcard) hxB (q.running_ridge k ω hk) hmax
    (by rw [hpiv]; exact (q.running_cap k ω hk).1)
    (by rw [hpiv]; exact (q.running_cap k ω hk).2)
    measurable_id (hm hk).1 (hm hk).2
    (by filter_upwards [hboundω hk] with y hy; exact hy.trans (mul_le_mul_of_nonneg_right hKC (Real.sqrt_nonneg t)))
    hηbounds.1 (hηbounds.2.1.trans (mul_le_mul_of_nonneg_right hKC ht.le))
  refine ⟨hx, ?_, ?_⟩
  · simpa only [l64Delta, Bool.false_eq_true, ↓reduceIte, id_eq, hpiv] using hout.2.2.1
  · simpa only [l64Delta, ↓reduceIte, id_eq, hpiv] using hout.2.2.2

theorem leverage_slow (d : ℕ) (hd : 3 ≤ d) (c K Cloc : ℝ)
    (hc : 0 < c) (hK : 1 ≤ K) (hCK : c ≤ K)
    (L : ℝ → ℝ) (hL : ∀ t, K ≤ L t) (hs : Slow L)
    (qlag : ℝ → ℝ) (hqlag : Tendsto qlag (𝓝[>] 0) (𝓝 0)) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧ (∀ t, 0 ≤ ε t) ∧ ∃ t0 : ℝ, 0 < t0 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : ℕ) (core : Finset (Fin n)) (t : ℝ) (r : Ω → Fin n → ℂ)
        (g0 : Ω → Matrix (Fin n) (Fin n) ℂ) (order : Fin n ≃ Fin (Fintype.card (Fin n)))
        (q : StoppedTrial (Ω := Ω) core t r g0 order)
        (dist : Fin n → Fin n → ℝ) (collapsed : ℕ → Ω → Fin n → Fin n → ℝ) (ell : ℝ),
      0 < t → t < t0 → 1 ≤ core.card → (core.card : ℝ) ≤ coreCap d t → (∀ ω, BroadBounds c K (r ω)) →
      (∀ ω i, fourthRow (scaledInverse t (g0 ω)) i ≤ (4 / 5) * fourthCap t) →
      (∀ ω i, ‖g0 ω i i - r ω i‖ ≤ qlag t * t ^ betaW) →
      TrialLocalInput q μ d c (L t) Cloc dist collapsed ell →
      LeverageDriftInput μ q.history (ε t) (fun k => {ω | k < q.stop ω})
        (onRunning (fun k => {ω | k < q.stop ω})
          (fun k ω => trialWeights t (r ω) (q.state k ω) (q.ridge k ω)))
        (onRunning (fun k => {ω | k < q.stop ω})
          (fun k ω => trialWeights t (r ω) (q.state (k + 1) ω) (q.ridge k ω))) := by
  let P : ℝ → ℝ → Prop := fun t e =>
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (core : Finset (Fin n)) (r : Ω → Fin n → ℂ)
      (g0 : Ω → Matrix (Fin n) (Fin n) ℂ) (order : Fin n ≃ Fin (Fintype.card (Fin n)))
      (q : StoppedTrial (Ω := Ω) core t r g0 order)
      (dist : Fin n → Fin n → ℝ) (collapsed : ℕ → Ω → Fin n → Fin n → ℝ) (ell : ℝ),
      1 ≤ core.card → (core.card : ℝ) ≤ coreCap d t → (∀ ω, BroadBounds c K (r ω)) →
      (∀ ω i, fourthRow (scaledInverse t (g0 ω)) i ≤ (4 / 5) * fourthCap t) →
      (∀ ω i, ‖g0 ω i i - r ω i‖ ≤ qlag t * t ^ betaW) →
      TrialLocalInput q μ d c (L t) Cloc dist collapsed ell →
      LeverageDriftInput μ q.history e (fun k => {ω | k < q.stop ω})
        (onRunning (fun k => {ω | k < q.stop ω}) (preW q))
        (onRunning (fun k => {ω | k < q.stop ω}) (postW q))
  have hP : ∀ e > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ → P t e := by
    intro e he
    obtain ⟨td, htd, hlaw⟩ := conditional_slow d hd c L hc (fun t => hK.trans (hL t)) hs e he
    obtain ⟨tp, htp, hpre⟩ := trial_running_prestate K hK c qlag hqlag
    let tl := pivotScale d c K
    have htl : 0 < tl := pivotScale_pos d hc hCK
    refine ⟨min td (min tp tl), lt_min htd (lt_min htp htl), ?_⟩
    intro t ht htt Ω _ μ _ n core r g0 order q dist collapsed ell _ hcard hb hfour hlag hin
    have httd : t < td := htt.trans_le (min_le_left _ _)
    have htlower := htt.trans_le (min_le_right _ _)
    have hprestate := hpre n core t r g0 order q ht
      (htlower.trans_le (min_le_left _ _)) hb hfour hlag
    have hpiv := located q ht (htlower.trans_le (min_le_right _ _)) hb hin
    have hbounds := hlaw μ q Cloc dist collapsed ell ht httd hcard
      (fun ω => widenBroad (hb ω) (hL t))
      (fun k ω hk => widenPrestate ht (hprestate k ω hk) (by linarith [hL t])) hin hpiv
    have hr : ∀ ω i, 0 < (r ω i).im := fun ω i => hc.trans_le ((hb ω).2 i).2.1
    refine ⟨integrable_total_onRunning_pre q μ, integrable_total_onRunning_post q μ,
      integrable_square_onRunning_pre q μ, integrable_square_onRunning_post q μ, ?_, ?_⟩
    · intro k
      filter_upwards [hbounds k, condExp_trialDelta false μ q ht hr k] with ω hbound hce hk
      obtain ⟨hx, hA, -⟩ := hbound hk
      have hfun : (fun y => kernelFn false q k (ω, y)) =
          fun y => l64Delta false (q.state k ω).M t
            (fun i : (q.state k ω).active => r ω i) (actCore (q.state k ω))
            ⟨q.pivot k ω, hx⟩ (q.ridge k ω) y := by
        funext y; exact kernelFn_eq_running false q k ω hk hx ht (hr ω) y
      have hmax : maxWeight (onRunning (fun k => {ω | k < q.stop ω}) (preW q) k ω) =
          maxWeight (preW q k ω) := by simp [onRunning, hk]
      rw [hmax]
      change |μ[trialDelta false q k | q.history k] ω| ≤ _
      rw [hce, hfun]
      exact hA
    · intro k
      filter_upwards [hbounds k, condExp_trialDelta true μ q ht hr k] with ω hbound hce hk
      obtain ⟨hx, -, hP⟩ := hbound hk
      have hfun : (fun y => kernelFn true q k (ω, y)) =
          fun y => l64Delta true (q.state k ω).M t
            (fun i : (q.state k ω).active => r ω i) (actCore (q.state k ω))
            ⟨q.pivot k ω, hx⟩ (q.ridge k ω) y := by
        funext y; exact kernelFn_eq_running true q k ω hk hx ht (hr ω) y
      have hmax : maxWeight (onRunning (fun k => {ω | k < q.stop ω}) (preW q) k ω) =
          maxWeight (preW q k ω) := by simp [onRunning, hk]
      rw [hmax]
      change μ[trialDelta true q k | q.history k] ω ≤ _
      rw [hce, hfun]
      exact hP
  obtain ⟨ε, hε, hεpos, t0, ht0, hmod⟩ := exists_tendsto_error_modulus hP
  refine ⟨ε, hε, hεpos, t0, ht0, ?_⟩
  intro Ω _ μ _ n core t r g0 order q dist collapsed ell ht htt hcore hcard hb hfour hlag hin
  exact hmod t ht htt μ n core r g0 order q dist collapsed ell hcore hcard hb hfour hlag hin

end Anderson.Scheduling.Schedule.Replay.Adaptive
