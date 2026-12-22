module

public import General.ConcreteProgramCap
public import General.ConcreteProgramBudget
public import AndersonAC.AgentS6.Count
public import AndersonAC.S6Heat.HeatCount
public import AndersonAC.AgentS6Conc.Bridge
public import AndersonAC.AgentS78.Construction.FinalInputs

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Uniform preparation of small components, allowing any support
constant absorbed by positive powers. Adapted from Yao Xu, AgentS6/Count
and S6/UniformPreparation (Apache-2.0). Both the conditional leverage
drift and the vector maximal estimate are discharged here. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Adaptive
open MeasureTheory ProbabilityTheory Filter Topology AndersonAC.S6
open AndersonAC.AgentS6 CT
set_option maxHeartbeats 2600000

theorem count_slow (d : ℕ) (hd : 3 ≤ d) (c K Cloc cConc : ℝ)
    (A qlag ε : ℝ → ℝ)
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0)) (hεpos : ∀ t, 0 ≤ ε t) :
    Mode d c K Cloc cConc A qlag ε countMode := by

  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ε t ≤ 1 / 20 ∧ (1 ≤ heatLimit t ∧
      2 * Real.exp (-Real.log 2 * (heatLimit t : ℝ) /
        (⌈10 * coreCap d t / leverageScale t⌉₊ : ℝ)) ≤
        (1 / 3) * Real.exp (-t ^ (-clearingExponent d))) := by
    filter_upwards [hε.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num)),
      count_scalar d hd] with t h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨t0, ht0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨t0, ht0, ?_⟩
  intro Ω _ μ _ n core t r g0 order q dist collapsed ell htt hyp _
  obtain ⟨hεt, hN1, hscal⟩ := hsub ⟨hyp.t_pos, htt⟩
  have hl : 0 < leverageScale t := Real.rpow_pos_of_pos hyp.t_pos _
  have hrr : 0 < coreCap d t := Real.rpow_pos_of_pos hyp.t_pos _
  have hinput := stoppedPotential q hyp (hεpos t) hεt
  have hσ : IsStoppingTime q.history (fun ω => (((fun _ : Ω => (0 : ℕ)) ω : ℕ) : WithTop ℕ)) :=
    isStoppingTime_const q.history 0
  have hcount := AndersonAC.SolS6.heatCount_proof Ω μ q.history (leverageScale t) (coreCap d t) (heatLimit t) q.stop
    (fun _ => 0) (phi q (leverageScale t)) hl hrr hinput hσ
  have htail := hcount.2 (heatLimit t) hN1
  have hms : hσ.measurableSpace = q.history 0 := IsStoppingTime.measurableSpace_const _ _
  refine ⟨{ω | heatLimit t ≤ q.stop ω}, ?_, fun ω h => le_of_eq h.symm, ?_⟩
  · have hm := q.history.le (heatLimit t - 1) _ (q.stopping (heatLimit t - 1)).compl
    convert hm using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro h h'
      have := (WithTop.coe_le_coe.mp h' : q.stop ω ≤ heatLimit t - 1); omega
    · intro h
      by_contra h''
      exact h (WithTop.coe_le_coe.mpr (show q.stop ω ≤ heatLimit t - 1 by omega))
  · rw [hms] at htail
    filter_upwards [htail] with ω hω
    simp only [Nat.sub_zero] at hω
    exact hω.trans hscal


/-- Conditional failure estimate with a threshold chosen before
the probability space or the state space dimension. -/
theorem preparation_slow (d : ℕ) (hd : 3 ≤ d) (c K Cloc : ℝ)
    (hc : 0 < c) (hK : 1 ≤ K) (hCK : c ≤ K) (hCloc : 0 ≤ Cloc)
    (A : ℝ → ℝ) (hA : ∀ t, K ≤ A t) (hslow : Slow A)
    (qlag : ℝ → ℝ) (hqlag : Tendsto qlag (𝓝[>] 0) (𝓝 0)) :
    ∃ t₀ > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (core : Finset (Fin n)) (t : ℝ) (r : Ω → Fin n → ℂ)
      (g0 : Ω → Matrix (Fin n) (Fin n) ℂ) (order : Fin n ≃ Fin (Fintype.card (Fin n)))
      (q : StoppedTrial (Ω := Ω) core t r g0 order)
      (dist : Fin n → Fin n → ℝ) (collapsed : ℕ → Ω → Fin n → Fin n → ℝ) (ell : ℝ),
    0 < t → t < t₀ → 1 ≤ core.card → (core.card : ℝ) ≤ coreCap d t →
    (∀ ω, BroadBounds c K (r ω)) →
    (∀ ω i, fourthRow (scaledInverse t (g0 ω)) i ≤ (4 / 5) * fourthCap t) →
    (∀ ω i, ‖g0 ω i i - r ω i‖ ≤ qlag t * t ^ betaW) →
    TrialLocalInput q μ d c (A t) Cloc dist collapsed ell →
    ∀ᵐ ω ∂μ, conditionalProbability μ (q.history 0) {ω | q.outcome ω = .fail} ω ≤
      Real.exp (-(t ^ (-clearingExponent d))) := by
  obtain ⟨cConc,hConc,hconc⟩ :=
    vectorConcentrationBridge_proof AndersonAC.AgentS78.concentrationInput_closed
  obtain ⟨ε,hε,hεpos,t₄,ht₄,h₄⟩ :=
    leverage_slow d hd c K Cloc hc hK hCK A hA hslow qlag hqlag
  obtain ⟨t₁,ht₁,h₁⟩ := count_slow d hd c K Cloc cConc A qlag ε hε hεpos
  obtain ⟨t₂,ht₂,h₂⟩ := budget_slow d hd c K Cloc cConc hc hK hCK hCloc hConc A hA hslow qlag ε hqlag
  obtain ⟨t₃,ht₃,h₃⟩ := cap_slow d hd c K Cloc cConc hc hK hCK hCloc hConc A hA hslow qlag ε hqlag
  refine ⟨min (min t₁ t₂) (min t₃ t₄),lt_min (lt_min ht₁ ht₂) (lt_min ht₃ ht₄),?_⟩
  intro Ω _ μ _ n core t r g0 order q dist collapsed ell ht htt hcore1 hcore hb hfourth hlag hloc
  simp only [lt_min_iff] at htt
  have hdrift := h₄ μ n core t r g0 order q dist collapsed ell ht htt.2.2 hcore1 hcore
    hb hfourth hlag hloc
  have hyp : PrepHyp d c (A t) Cloc cConc μ qlag ε core t r g0 order q dist collapsed ell :=
    ⟨ht,hcore1,hcore,(fun ω => widenBroad (hb ω) (hA t)),hfourth,hlag,hloc,hconc Ω μ q.history,hdrift⟩
  obtain ⟨G1,hG1,hm1,hp1⟩ := h₁ μ n core t r g0 order q dist collapsed ell htt.1.1 hyp hb
  obtain ⟨G2,hG2,hm2,hp2⟩ := h₂ μ n core t r g0 order q dist collapsed ell htt.1.2 hyp hb
  obtain ⟨G3,hG3,hm3,hp3⟩ := h₃ μ n core t r g0 order q dist collapsed ell htt.2.1 hyp hb
  have hA : MeasurableSet {ω | q.outcome ω = .fail} :=
    q.outcome_measurable (MeasurableSpace.measurableSet_top (s := {TrialOutcome.fail}))
  have hcover : {ω | q.outcome ω = .fail} ⊆ G1 ∪ G2 ∪ G3 := by
    intro ω hω
    rcases q.fail_reason ω hω with h|h|h
    · exact Or.inl (Or.inl (hm1 ω h))
    · exact Or.inl (Or.inr (hm2 ω h))
    · exact Or.inr (hm3 ω h)
  filter_upwards [condProb_le_three μ q.history 0 hG1 hG2 hG3 hA hcover,hp1,hp2,hp3]
    with ω h h1 h2 h3
  linarith

end Anderson.Scheduling.Schedule.Replay.Adaptive
