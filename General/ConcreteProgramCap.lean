module

public import General.ConcreteProgramBias
public import General.ConcreteProgramStretch
public import AndersonAC.AgentS6Cap.CapTail

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Uniform tail for the leverage-cap mode.
Adapted from Yao Xu, AgentS6Cap/CapTail.lean (Apache-2.0).
We retain the exact reciprocal concentration rate of each row. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Adaptive
open MeasureTheory ProbabilityTheory Filter Topology AndersonAC.S6
open AndersonAC.AgentS6 CT
set_option maxHeartbeats 2600000

def capRate (a X Y : ℝ) :=
  a * min (1 / (128 * Y^2 * (2*(2*X)+1))) (1 / (8 * Y * (2 * Real.sqrt X + 1)))

theorem capRate_pos {a X Y : ℝ} (ha : 0 < a) (hx : 0 < X) (hy : 0 < Y) :
    0 < capRate a X Y := by
  unfold capRate
  positivity

theorem capRate_slow {X Y : ℝ → ℝ} (a : ℝ) (sx : Slow X) (sy : Slow Y)
    (hx : ∀ t, 0 < X t) (hy : ∀ t, 0 < Y t) :
    Slow (fun t => (capRate a (X t) (Y t))⁻¹) := by
  simp only [capRate,mul_inv]
  refine (Slow.const a⁻¹).mul (Slow.inv_min ?_ ?_ ?_ ?_)
  · simp only [one_div,inv_inv]
    exact ((Slow.const 128).mul (sy.pow 2)).mul
      (((Slow.const 2).mul ((Slow.const 2).mul sx)).add (Slow.const 1))
  · simp only [one_div,inv_inv]
    exact ((Slow.const 8).mul sy).mul (((Slow.const 2).mul sx.sqrt).add (Slow.const 1))
  · intro t
    have := hx t
    have := hy t
    positivity
  · intro t
    have := hx t
    have := hy t
    positivity

theorem cap_slow (d : ℕ) (hd : 3 ≤ d) (c K₀ Cloc cConc : ℝ)
    (hc : 0 < c) (hK₀ : 1 ≤ K₀) (hCK : c ≤ K₀) (hCloc : 0 ≤ Cloc) (hConc : 0 < cConc)
    (A : ℝ → ℝ) (hA : ∀ t, K₀ ≤ A t) (hslow : Slow A)
    (qlag ε : ℝ → ℝ) (hqlag : Tendsto qlag (𝓝[>] 0) (𝓝 0)) :
    Mode d c K₀ Cloc cConc A qlag ε capMode := by
  let X := fun t => 3 * A t + 1
  let Y := fun t => rowCost (X t) c
  let Z := fun t => X t / c
  have ha (t) : 1 ≤ A t := hK₀.trans (hA t)
  have hx (t) : 1 ≤ X t := by unfold X; linarith [ha t]
  have hx' (t) := zero_lt_one.trans_le (hx t)
  have hy (t) : 0 < Y t := rowCost_pos (hx' t).le hc
  have hz (t) : 0 < Z t := div_pos (hx' t) hc
  have sx : Slow X := ((Slow.const 3).mul hslow).add (Slow.const 1)
  have sy : Slow Y := rowCost_slow sx c
  have sz : Slow Z := sx.div c
  obtain ⟨t_row,ht_row,hrow2⟩ := row_bounds d c Cloc hc (fun t => (hx' t).le) sx
  obtain ⟨t_pre,ht_pre,hpre⟩ := trial_running_prestate K₀ hK₀ c qlag hqlag
  have hbias_ev := row_bias_slow d sy ((Slow.const 4).mul sz)
    (fun t => (hy t).le) (fun t => mul_nonneg (by norm_num) (hz t).le)
  obtain ⟨-, hmargin_ev⟩ := leverage_bias_margins d hd

  let a_exp : ℝ := (27 / 100) * AndersonAC.S6.delta
  let kap : ℝ := clearingExponent d
  have hkap_pos : 0 < kap := clearingExponent_pos d hd
  have hkap_lt : kap < a_exp := by
    unfold kap clearingExponent a_exp eh e0 nu AndersonAC.S6.delta
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hnu_nn : 0 ≤ (1 / 100000 : ℝ) * (1 / 100) / (d : ℝ) := by positivity
    have hnu_le : (1 / 100000 : ℝ) * (1 / 100) / (d : ℝ) ≤ 1 / 30000000 := by
      rw [div_le_iff₀ (by positivity : 0 < (d : ℝ))]
      nlinarith
    linarith
  let p_exp : ℝ := (d : ℝ) * max Cloc 4
  let A₀ := fun t => 4 * (X t * (3 : ℝ) ^ d)
  let c₀ := fun t => capRate cConc (Z t) (Y t)
  have hA₀ : Slow A₀ := (Slow.const 4).mul (sx.mul (Slow.const _))
  have hc₀ (t) : 0 < c₀ t := capRate_pos hConc (hz t) (hy t)
  have hpoly_ev := hA₀.poly (capRate_slow cConc sz sy hz hy) hc₀ p_exp hkap_pos hkap_lt
  have hlt : ∀ a : ℝ, 0 < a → ∀ᶠ t in 𝓝[>] (0:ℝ), t < a := fun _ h =>
    nhdsWithin_le_nhds (Iio_mem_nhds h)
  have hev := (hlt (pivotScale d c K₀) (pivotScale_pos d hc hCK)).and
    ((hlt t_pre ht_pre).and ((hlt t_row ht_row).and ((hlt 1 one_pos).and
    (hbias_ev.and (hmargin_ev.and hpoly_ev)))))
  obtain ⟨t₀,ht₀,hsub⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hev
  refine ⟨t₀,ht₀,?_⟩
  intro Ω _ μ _ n core t r g0 order q dist collapsed ell htt hyp hB
  have ht := hyp.t_pos
  obtain ⟨htt_loc,htt_pre,htt_row,htt1,hbias_small,hmargin,hpoly⟩ :=
    hsub (show t ∈ Set.Ioo 0 t₀ from ⟨ht,htt⟩)
  let K := A t
  let K2 := X t
  let L2 := Y t
  let c_per := c₀ t
  let A_union := 4 * (K2 * (3:ℝ)^d)
  have hK : 1 ≤ K := ha t
  have hK2 : 1 ≤ K2 := hx t
  have hKle : K ≤ K2 := by unfold K2 X; linarith [ha t]
  have hL2 : 0 < L2 := hy t
  have ht1 : t ≤ 1 := le_of_lt htt1
  have hcore : core.Nonempty := Finset.card_pos.mp (Nat.zero_lt_one.trans_le hyp.core_one)
  have hbroad2 : ∀ ω, BroadBounds c K2 (r ω) :=
    fun ω => broadBounds_mono_K c K K2 (r ω) (hyp.broad ω) hKle
  have hlocal2 : TrialLocalInput q μ d c K2 Cloc dist collapsed ell :=
    trialLocalInput_mono_K q hyp.local_input ht hKle
  have hpiv : ∀ k ω, k < q.stop ω → distanceToCore dist core (q.pivot k ω) < ell / 2 :=
    located q ht htt_loc hB hyp.local_input
  have hprestate : ∀ k ω, k < q.stop ω → HeatPrestate t K2
      (fun i : {i // i ∈ (q.state k ω).active} => r ω i)
      (trialInverse t (r ω) (q.state k ω)) :=
    fun k ω hk => widenPrestate ht
      (hpre n core t r g0 order q ht htt_pre hB hyp.start_fourth hyp.start_lag k ω hk)
      (by unfold K2 X; linarith [hA t])
  have hrow_all := hrow2 μ n core t r g0 order q dist collapsed ell ht htt_row
    hyp.core_cap hbroad2 hlocal2 hpiv hprestate
  let M : Finset (Fin n) := Finset.univ.filter (fun i => distanceToCore dist core i < ell / 2)
  let E : Fin n → Set Ω := fun i =>
    {ω | ∃ s : ℕ, s ≤ heatLimit t ∧ leverageScale t / 2 < |∑ k ∈ Finset.range s, recordedLeverageIncrement q k ω i|}
  have hE_meas : ∀ i ∈ M, MeasurableSet (E i) := by
    intro i _
    exact rowCrossing_measurable q (heatLimit t) i
  have hrow_tail : ∀ i ∈ M, ∀ᵐ ω ∂μ,
      conditionalProbability μ (q.history 0) (E i) ω ≤
        4 * Real.exp (-c_per * t ^ (-a_exp)) := by
    intro i _
    have hrowBias : ∀ k, ∀ᵐ ω ∂μ, k < q.stop ω →
        |μ[(fun ω => recordedLeverageIncrement q k ω i) | q.history k] ω| ≤
          oneRowBias d t L2 ‖heatV q k ω i‖ := by
      intro k
      exact (hrow_all k i).1
    have hrowJump : ∀ k ω, k < q.stop ω →
        |recordedLeverageIncrement q k ω i| ≤ oneRowJump t L2 ‖heatV q k ω i‖ :=
      fun k ω hk => (hrow_all k i).2 ω hk
    have hstart : ∀ ω j, fourthRow (scaledInverse t (g0 ω)) j ≤ (4 / 5) * fourthCap t :=
      hyp.start_fourth
    exact row_crossing_tail q i d ht ht1 hc hK2 hL2 hConc hbroad2 hstart hyp.concentration
      hrowBias hrowJump hmargin hbias_small
  refine ⟨⋃ i ∈ M, E i, Finset.measurableSet_biUnion M (fun i hi => hE_meas i hi), ?_, ?_⟩
  · intro ω hcapω
    obtain ⟨i, hi, s, hs, hcross⟩ := cap_rows q ht htt_loc hB hyp.local_input ω hcapω
    have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hEi : ω ∈ E i := by
      dsimp [E]
      exact ⟨s, hs, hcross⟩
    have hmem : ω ∈ ⋃ i ∈ M, E i := by
      simp only [Set.mem_iUnion]
      exact ⟨i, hiM, hEi⟩
    exact hmem
  · have htail_all : ∀ᵐ ω ∂μ, ∀ i ∈ M,
        conditionalProbability μ (q.history 0) (E i) ω ≤
          4 * Real.exp (-c_per * t ^ (-a_exp)) := by
      rw [eventually_all_finset]
      intro i hi
      exact hrow_tail i hi
    have hbound_nonneg : 0 ≤ (4 : ℝ) * Real.exp (-c_per * t ^ (-a_exp)) := by positivity
    have hcard_le : ((M.card : ℝ)) ≤ (K2 * (3 : ℝ) ^ d) * t ^ (-p_exp) := by
      have h := monitored_card_poly hlocal2 ht ht1 hK2 hCloc hcore
      simpa [M, p_exp] using h
    filter_upwards [condProb_finset_union_le_sum μ q.history M E hE_meas, htail_all] with ω hunion htail
    have hsum_le : ∑ i ∈ M, conditionalProbability μ (q.history 0) (E i) ω ≤
        (M.card : ℝ) * (4 * Real.exp (-c_per * t ^ (-a_exp))) := by
      have h := Finset.sum_le_card_nsmul M
        (fun i => conditionalProbability μ (q.history 0) (E i) ω)
        (4 * Real.exp (-c_per * t ^ (-a_exp))) (fun i hi => htail i hi)
      simpa [nsmul_eq_mul] using h
    have hprod_le : (M.card : ℝ) * (4 * Real.exp (-c_per * t ^ (-a_exp))) ≤
        A_union * t ^ (-p_exp) * Real.exp (-c_per * t ^ (-a_exp)) := by
      change _ ≤ (4 * (K2 * (3:ℝ)^d)) * t ^ (-p_exp) * Real.exp (-c_per * t ^ (-a_exp))
      have hcard' : (M.card : ℝ) ≤ (K2 * (3 : ℝ) ^ d) * t ^ (-p_exp) := hcard_le
      calc (M.card : ℝ) * (4 * Real.exp (-c_per * t ^ (-a_exp)))
          = ((M.card : ℝ)) * 4 * Real.exp (-c_per * t ^ (-a_exp)) := by ring
        _ ≤ (((K2 * (3 : ℝ) ^ d) * t ^ (-p_exp))) * 4 * Real.exp (-c_per * t ^ (-a_exp)) := by
          gcongr
        _ = 4 * (K2 * (3 : ℝ) ^ d) * t ^ (-p_exp) * Real.exp (-c_per * t ^ (-a_exp)) := by ring
    have htotal := hunion.trans (hsum_le.trans hprod_le)
    have htotal' := htotal.trans hpoly
    -- `kap` is definitionally `clearingExponent d`.
    simpa [kap] using htotal'

end Anderson.Scheduling.Schedule.Replay.Adaptive
