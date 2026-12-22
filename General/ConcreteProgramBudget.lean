module

public import General.ConcreteProgramCompressed
public import General.ConcreteProgramLeverage
public import AndersonAC.AgentS6Budget.Final

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale dependent distortion budget event. Adapted from Yao Xu,
AgentS6Budget/Final.lean (Apache-2.0). Both the scalar expansion and
the concentration tail allow slow support constants. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Adaptive
open MeasureTheory Filter Topology AndersonAC.S6
open AndersonAC.AgentS6 AndersonAC.AgentS6Budget CT
set_option maxHeartbeats 2600000

theorem budget_slow (d : ℕ) (hd : 3 ≤ d) (c K₀ Cloc cConc : ℝ)
    (hc : 0 < c) (hK₀ : 1 ≤ K₀) (hCK : c ≤ K₀) (hCloc : 0 ≤ Cloc) (hConc : 0 < cConc)
    (A : ℝ → ℝ) (hA : ∀ t, K₀ ≤ A t) (hslow : Slow A)
    (qlag ε : ℝ → ℝ) (hqlag : Tendsto qlag (𝓝[>] 0) (𝓝 0)) :
    Mode d c K₀ Cloc cConc A qlag ε budgetMode := by
  let X := fun t => 3 * A t + 1
  let Y := fun t => 4 * X t
  let Z := fun t => X t / c
  have ha (t) : 1 ≤ A t := hK₀.trans (hA t)
  have hx (t) : 1 ≤ X t := by unfold X; linarith [ha t]
  have hx' (t) := zero_lt_one.trans_le (hx t)
  have hy (t) : 0 < Y t := mul_pos (by norm_num) (hx' t)
  have hz (t) : 0 < Z t := div_pos (hx' t) hc
  have sx : Slow X := ((Slow.const 3).mul hslow).add (Slow.const 1)
  have sy : Slow Y := (Slow.const 4).mul sx
  have sz : Slow Z := sx.div c
  let B := fun t => cConc * rate (Y t) (Z t)
  have hb (t) : 0 < B t := mul_pos hConc (rate_pos (hy t) (hz t))
  have sb : Slow (fun t => (B t)⁻¹) := by
    simp only [B,mul_inv]
    exact (Slow.const _).mul (rate_slow sy sz hy hz)
  obtain ⟨tp,htp,hpre⟩ := trial_running_prestate K₀ hK₀ c qlag hqlag
  obtain ⟨Cf,cf,tf,hCf,hcf,htf,hfar⟩ := far_mass_uniform d c hc
  have h₁ := ((Slow.const 80).mul (sx.pow 5)).absorb
    (show 0 < (21/100)*AndersonAC.S6.delta by norm_num [AndersonAC.S6.delta])
    (show (0:ℝ) < 1/4 by norm_num)
  have h₂ := (((Slow.const 40).mul (sx.pow 5)).mul sz.sqrt).absorb
    (show 0 < (14/100)*AndersonAC.S6.delta by norm_num [AndersonAC.S6.delta])
    (show (0:ℝ) < 1/4 by norm_num)
  have h₃ := (((Slow.const 20).mul (sx.pow 5)).mul sz).absorb
    (show 0 < (135/1000)*AndersonAC.S6.delta by norm_num [AndersonAC.S6.delta])
    (show (0:ℝ) < 1/4 by norm_num)
  have h₄ := ((Slow.const 4).mul (sx.pow 2)).absorb
    (show (0:ℝ) < 1/2 by norm_num) zero_lt_one
  have hext := exterior_small d Cf cf hCf.le hcf hslow sy sz (fun t => (hy t).le)
  have huni := union_small d hd Cloc hCloc ha hb hslow sb
  have hlt : ∀ a : ℝ, 0 < a → ∀ᶠ t in 𝓝[>] (0:ℝ), t < a := fun _ h =>
    nhdsWithin_le_nhds (Iio_mem_nhds h)
  have hev := (hlt tp htp).and ((hlt (pivotScale d c K₀) (pivotScale_pos d hc hCK)).and
    ((hlt tf htf).and ((hlt (1/4) (by norm_num)).and
    (h₁.and (h₂.and (h₃.and (h₄.and (hext.and huni))))))))
  obtain ⟨t₀,ht₀,hsub⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hev
  refine ⟨t₀,ht₀,?_⟩
  intro Ω _ μ _ n core t r g0 order q dist collapsed ell htt hyp hB
  have ht := hyp.t_pos
  obtain ⟨httP,httL,httF,ht4,hbe,hbr,hbf,hsm,hext,huni⟩ := hsub (show t ∈ Set.Ioo 0 t₀ from ⟨ht,htt⟩)
  let K := A t
  let C := X t
  let L := Y t
  let W := Z t
  have hK : 1 ≤ K := ha t
  have hC : 1 ≤ C := hx t
  have hC0 : 0 < C := hx' t
  have hKC : K ≤ C := by unfold C X; unfold K at *; linarith
  have hL : 0 < L := hy t
  have hW : 0 < W := hz t
  have ht1 : t ≤ 1 := by linarith
  have hN : 1 ≤ heatLimit t := heatLimit_one_le ht (by linarith)
  have hsmall : AndersonAC.L64.Small t C := ⟨ht,ht1,hC0.le,by rw [Real.sqrt_eq_rpow]; exact hsm⟩
  have hcore : core.Nonempty := Finset.card_pos.mp (Nat.zero_lt_one.trans_le hyp.core_one)
  have hr : ∀ ω i, c ≤ (r ω i).im := fun ω i => ((hyp.broad ω).2 i).2.1
  have hpre₀ := hpre n core t r g0 order q ht httP hB hyp.start_fourth hyp.start_lag
  have hprestate := fun k ω hk => widenPrestate ht (hpre₀ k ω hk)
    (show 3*K₀+1 ≤ C by unfold C X; linarith [hA t])
  have hpiv := located q ht httL hB hyp.local_input
  obtain ⟨b,hb',_,hcompressed⟩ := compressed_with_rate C c cConc hC hc hConc
  have hb'' : cConc * b = B t := by rw [hb']

  let Q := monitoringRegion dist core t ell
  obtain ⟨G, hG, htests, hprob⟩ := hcompressed μ n core t r g0 order q d K Cloc dist collapsed ell Q
    ht ht1 hN hKC hsmall hr hyp.start_fourth hprestate hyp.local_input hpiv hyp.concentration hbe hbr hbf
  have hcoef := runningCoefficient_bounds μ q d c K Cloc C dist collapsed ell hyp.local_input
    hC hKC hsmall hprestate hpiv
  have hmass := heatColumn_square_sum_le q ht c C hc hC0.le hr hprestate
  have hfarall := hfar K hK n core t r g0 order q μ Cloc dist collapsed ell ht ht4.le httF hcore hyp.local_input hpiv
  have htail : ∀ ω, ‖frobVector (scaledInverse t ((q.state (q.stop ω) ω).hatG - g0 ω) -
      compressMatrix Q (scaledInverse t ((q.state (q.stop ω) ω).hatG - g0 ω)))‖ ≤
        Real.sqrt t * entryBudget t / 2 := by
    intro ω
    exact (cumulative_exterior_bound q ht ω (fun i => hc.trans_le (hr ω i)) Q L
      (Cf * K ^ 3 / t * t ^ (-(d : ℝ)) * Real.exp (-cf * t ^ (-4 : ℤ))) W
      hL.le (by positivity) hW.le (fun k => hcoef.1 k ω) (fun k => hmass k ω)
        (fun k => hfarall k ω)).trans hext
  have her := scaled_entry_le_row_threshold ht ht1
  have hrf := row_le_frobenius_threshold ht ht1 hN
  have hell : 0 ≤ ell := (by positivity : 0 ≤ (1 / 256 : ℝ) * t ^ (-4 : ℤ)).trans hyp.local_input.ell_lower
  have hcard : (Q.card : ℝ) ≤ K * 5 ^ d * t ^ (-(d : ℝ) * (Cloc + 5)) := by
    apply monitoring_card_polynomial d K Cloc (by linarith) hCloc ht ht1 hell hyp.local_input.ell_upper
    exact monitored_card hyp.local_input (ell / 2 + t ^ (-5 : ℤ) + 1) (by positivity) hcore
  refine ⟨G, hG, ?_, ?_⟩
  · intro ω hfail
    by_contra hnot
    obtain ⟨he, hr, hf⟩ := htests ω hnot
    exact hfail (budgetsHold_of_compression t ht (g0 ω) (q.state (q.stop ω) ω).hatG Q
      (Real.sqrt t * entryBudget t / 2) he hr hf (htail ω) le_rfl
      (div_le_div_of_nonneg_right her (by norm_num))
      (div_le_div_of_nonneg_right (her.trans hrf) (by norm_num)))
  · filter_upwards [hprob] with ω hω
    exact hω.trans (by
      have hh := huni Q.card (Nat.cast_nonneg _) hcard
      rw [← hb''] at hh
      simpa only [neg_mul,mul_assoc] using hh)

end Anderson.Scheduling.Schedule.Replay.Adaptive
