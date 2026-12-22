module

public import General.ConcreteProgramDrift
public import AndersonAC.AgentS6.CapReduction

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Failure-mode estimates with a fixed damping window and a distinct
scale-dependent support bound. The deterministic location threshold
depends on the damping window alone. The cap reduction uses the
prefix argument of Yao Xu, AgentS6/CapReduction.lean (Apache-2.0). -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Adaptive
open MeasureTheory Scales Filter Topology AndersonAC AndersonAC.S6 AndersonAC.AgentS6
open AndersonAC.SolS6 CT
set_option maxHeartbeats 1500000

def Mode (d : ℕ) (c K Cloc cConc : ℝ) (L qlag ε : ℝ → ℝ)
    (mode : ∀ {Ω : Type} [MeasurableSpace Ω], TrialMode Ω) : Prop :=
  ∃ t₀ > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (core : Finset (Fin n)) (t : ℝ) (r : Ω → Fin n → ℂ)
    (g0 : Ω → Matrix (Fin n) (Fin n) ℂ) (order : Fin n ≃ Fin (Fintype.card (Fin n)))
    (q : StoppedTrial (Ω := Ω) core t r g0 order)
    (dist : Fin n → Fin n → ℝ) (collapsed : ℕ → Ω → Fin n → Fin n → ℝ) (ell : ℝ),
    t < t₀ → PrepHyp d c (L t) Cloc cConc μ qlag ε core t r g0 order q dist collapsed ell →
    (∀ ω, BroadBounds c K (r ω)) →
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ ω, mode n core t r g0 order q ω → ω ∈ G) ∧
      ∀ᵐ ω ∂μ, conditionalProbability μ (q.history 0) G ω ≤
        (1 / 3) * Real.exp (-t ^ (-clearingExponent d))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n : ℕ} {c K L Cloc ell t : ℝ} {core : Finset (Fin n)}
    {r : Ω → Fin n → ℂ} {g0 : Ω → Matrix (Fin n) (Fin n) ℂ}
    {order : Fin n ≃ Fin (Fintype.card (Fin n))}
    {dist : Fin n → Fin n → ℝ} {D : ℕ → Ω → Fin n → Fin n → ℝ}
    (q : StoppedTrial (Ω := Ω) core t r g0 order)

theorem located (ht : 0 < t) (hs : t < pivotScale d c K)
    (hb : ∀ ω, BroadBounds c K (r ω))
    (hin : TrialLocalInput q μ d c L Cloc dist D ell) :
    ∀ k ω, k < q.stop ω → distanceToCore dist core (q.pivot k ω) < ell / 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ω hk
    have hprior : ∀ l < k, distanceToCore dist core (q.pivot l ω) < ell / 2 :=
      fun l hl => ih l hl ω (by omega)
    exact pivot_near q _ _ ht hs hin.ell_lower k ω hk (hb ω) (hin.metric k ω hk.le hprior)
      (hin.range_geometry k ω hk.le hprior)

theorem far (ht : 0 < t) (hs : t < pivotScale d c K)
    (hb : ∀ ω, BroadBounds c K (r ω))
    (hin : TrialLocalInput q μ d c L Cloc dist D ell)
    (k : ℕ) (ω : Ω) (hk : k ≤ q.stop ω) (τ : ℝ) (hτ : 0 < τ) (i : Fin n)
    (hi : ell / 2 ≤ distanceToCore dist core i) :
    trialWeights t (r ω) (q.state k ω) τ i < 2 * leverageScale t := by
  have hprior : ∀ l < k, distanceToCore dist core (q.pivot l ω) < ell / 2 :=
    fun l hl => located q ht hs hb hin l ω (by omega)
  obtain ⟨H,hgeo⟩ := hin.range_geometry k ω hk hprior
  let a := localizationRate d c
  let b := 2 * Real.sqrt (K/c)
  let C := trialCross t (r ω) (q.state k ω)
  let w := trialWeights t (r ω) (q.state k ω) τ
  have hc := (hb ω).1
  have hK : c ≤ K := ((hb ω).2 i).2.1.trans ((hb ω).2 i).2.2
  have ht1 : t ≤ 1 := (hs.trans_le (min_le_left _ _)).le.trans (by norm_num)
  have ha : 0 < a := (localization_rate_bound d c hc).1
  have hL : 0 < b^2 := by have := hc.trans_le hK; unfold b; positivity
  have hdist := distanceToCore_metric dist (D k ω) core _ (Real.rpow_nonneg ht.le _)
    (hin.metric k ω hk hprior)
  have hw : ∀ x, w x ≤ b ^ 2 * Real.exp (-2 * a * t *
      max (distanceToCore dist core x / 2 - t ^ (-(103 / 100 : ℝ)) - 1) 0) := by
    intro x
    have h₁ : w x ≤ projectionWeight C x :=
      ((ridgeAlgebra_proof _ _ C _ hτ).2.2.2.2.1 x).2
    refine (h₁.trans (exterior_projection ht ht1 (hb ω) hK hgeo x)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (localization_rate_bound d c hc).1.le) ht.le)
    exact max_le_max (by linarith [hdist x]) le_rfl
  by_contra! h
  exact not_lt.mpr hi (pivot_location_at ha hL ht hs w (distanceToCore dist core) ell
    hin.ell_lower hw _ h)

theorem cap_rows (ht : 0 < t) (hs : t < pivotScale d c K)
    (hb : ∀ ω, BroadBounds c K (r ω))
    (hin : TrialLocalInput q μ d c L Cloc dist D ell)
    (ω : Ω) (hcap : capMode n core t r g0 order q ω) :
    ∃ i, distanceToCore dist core i < ell / 2 ∧ ∃ s ≤ heatLimit t,
      leverageScale t / 2 < |∑ k ∈ Finset.range s, recordedLeverageIncrement q k ω i| := by
  have ht1' : t ≤ 1 := (hs.trans_le (min_le_left _ _)).le.trans (by norm_num)

  have hl : 0 < leverageScale t := Real.rpow_pos_of_pos ht _
  have hr : ∀ i, 0 < (r ω i).im := fun i =>
    lt_of_lt_of_le (hb ω).1 ((hb ω).2 i).2.1
  unfold capMode at hcap
  rcases Nat.eq_zero_or_pos (q.stop ω) with h0 | hpos
  · have := not_capMode_stop_zero q ht ht1' ω hr h0
    linarith
  by_contra hno
  push_neg at hno
  have hpre : ∀ i, (∀ s, |∑ k ∈ Finset.range s, recordedLeverageIncrement q k ω i| ≤
      leverageScale t / 2) ∨
      trialWeights t (r ω) (q.state (q.stop ω) ω) (q.ridge (q.stop ω - 1) ω) i ≤
        3 * leverageScale t := by
    intro i
    by_cases hD : distanceToCore dist core i < ell / 2
    · left
      intro s
      have hzero : ∀ k, q.stop ω ≤ k → recordedLeverageIncrement q k ω i = 0 := by
        intro k hk
        unfold recordedLeverageIncrement
        rw [ite_eq_right (fun h => absurd h.1 (not_lt.mpr hk))]
      have hsum : ∑ k ∈ Finset.range s, recordedLeverageIncrement q k ω i =
          ∑ k ∈ Finset.range (min s (q.stop ω)), recordedLeverageIncrement q k ω i := by
        rcases le_total s (q.stop ω) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, ← Finset.sum_range_add_sum_Ico _ h]
          rw [Finset.sum_eq_zero (fun k hk => hzero k (Finset.mem_Ico.mp hk).1), add_zero]
      rw [hsum]
      exact hno i hD _ ((min_le_right _ _).trans (q.finite_stop ω))
    · right
      have hτ := q.running_ridge (q.stop ω - 1) ω (by omega)
      have := far q ht hs hb hin (q.stop ω) ω le_rfl
        _ hτ i (le_of_not_gt hD)
      linarith
  have := cap_of_prefix q ht ht1' ω hr hpos hpre
  linarith

end Anderson.Scheduling.Schedule.Replay.Adaptive
