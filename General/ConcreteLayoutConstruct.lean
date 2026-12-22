module

public import General.ConcreteLayoutInput

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Adapted from AndersonAC.AgentS6Construct.Construct, theorem
`AndersonAC.S6.construct_stopped_trial`. We retain the defining pivot and
residual identities and record that the outcome can be read at the stop,
before the next scalar is opened.
-/
noncomputable section
open scoped Matrix
open MeasureTheory

namespace AndersonAC.S6

open AndersonAC.AgentS6Construct

set_option maxHeartbeats 1000000 in
/-- Proposition 6.6, construction part: the adaptive stopped trial exists and is adapted
to the query history (06-clearing.tex:788–850, 1115–1118). -/
theorem construct_identified {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*}
    [MeasurableSpace ι] [Nonempty ι] (core : Finset ι) (t c K : ℝ) (r : Ω → ι → ℂ)
    (M0 : Ω → Matrix ι ι ℝ) (ξ : ι → Ω → ℝ) (F0 : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (order : ι ≃ Fin (Fintype.card ι)) (ht : 0 < t)
    (hl : leverageScale t < 2) (_hN : 1 ≤ heatLimit t) (hr : ∀ ω, BroadBounds c K (r ω))
    (hM : ∀ ω, (M0 ω).IsSymm) (hM0 : StronglyMeasurable[F0] M0)
    (hr0 : StronglyMeasurable[F0] r) (hξ : ∀ i, Measurable (ξ i)) (hF : F0 ≤ mΩ)
    (hterminal : ∀ ω (T : Finset ι), IsUnit
      (((M0 ω + Matrix.diagonal (fun i => ξ i ω)).submatrix
        (fun i : {i // i ∈ T} => (i : ι)) (fun i : {i // i ∈ T} => (i : ι))).det)) :
    ∃ q : StoppedTrial core t r (fun ω => activeInverse (M0 ω) t (r ω)) order,
      (∀ k, q.history k = queryHistory F0 q.pivot q.residual k) ∧
      (∀ ω (i j : ↥(q.state 0 ω).active), (q.state 0 ω).M i j = M0 ω i j) ∧
      q.pivot = pivotAt core t r M0 hM ξ order ∧
      q.residual = residualAt core t r M0 hM ξ order ∧
      ∀ k, ∃ f : Ω → TrialOutcome, Measurable[q.history k] f ∧
        ∀ ω, q.stop ω = k → q.outcome ω = f ω := by
  classical
  have hrpos : ∀ ω i, 0 < (r ω i).im := fun ω i =>
    lt_of_lt_of_le (hr ω).1 ((hr ω).2 i).2.1
  have hlpos : 0 < leverageScale t := Real.rpow_pos_of_pos ht _
  have hrF0 : Measurable[F0] r := hr0.measurable
  have hgF0 : Measurable[F0] (fun ω => activeInverse (M0 ω) t (r ω)) :=
    measurable_activeInverse (mΩ := F0) (F0 := F0) t M0 r le_rfl hM0 hr0
  -- Ambient measurability of the observables.
  have hA : ∀ k, Measurable (fun ω => (runAt core t r M0 hM ξ order ω k).obs) :=
    runAt_obs_measurable_of core t ht r hrpos M0 hM ξ order hterminal (fun _ => mΩ)
      monotone_const (fun _ => hrF0.mono hF le_rfl) (fun _ => hgF0.mono hF le_rfl)
      (fun k hk => residualAt_measurable core t ht r M0 hM ξ order hterminal hξ k hk
        (hrF0.mono hF le_rfl))
  -- The query history.
  let hist : ℕ → MeasurableSpace Ω := fun k =>
    queryHistory F0 (pivotAt core t r M0 hM ξ order) (residualAt core t r M0 hM ξ order) k
  have hF0hist : ∀ k, F0 ≤ hist k := fun k =>
    le_queryHistory F0 (pivotAt core t r M0 hM ξ order) (residualAt core t r M0 hM ξ order) k
  have hmono : Monotone hist :=
    queryHistory_mono F0 (pivotAt core t r M0 hM ξ order) (residualAt core t r M0 hM ξ order)
  have hresHist : ∀ k, Measurable[hist (k + 1)] (residualAt core t r M0 hM ξ order k) :=
    fun k => measurable_residual_queryHistory F0 (pivotAt core t r M0 hM ξ order)
      (residualAt core t r M0 hM ξ order) k
  have hRhist : ∀ k, Measurable[hist k] r := fun k => hrF0.mono (hF0hist k) le_rfl
  have hB : ∀ k, Measurable[hist k] (fun ω => (runAt core t r M0 hM ξ order ω k).obs) :=
    runAt_obs_measurable_of core t ht r hrpos M0 hM ξ order hterminal hist hmono hRhist
      (fun k => hgF0.mono (hF0hist k) le_rfl) (fun k _ => hresHist k)
  have hpivA : ∀ k, Measurable (pivotAt core t r M0 hM ξ order k) := fun k =>
    (pivotAt_measurable_top core t ht r M0 hM ξ order hterminal mΩ k (hA k)
      (hrF0.mono hF le_rfl)).mono le_rfl le_top
  have hresA : ∀ k, Measurable (residualAt core t r M0 hM ξ order k) := fun k =>
    residualAt_measurable core t ht r M0 hM ξ order hterminal hξ k (hA k)
      (hrF0.mono hF le_rfl)
  have hle : ∀ k, hist k ≤ mΩ := fun k =>
    queryHistory_le F0 mΩ (pivotAt core t r M0 hM ξ order) (residualAt core t r M0 hM ξ order)
      hF hpivA hresA k
  let H : Filtration ℕ mΩ := ⟨hist, hmono, hle⟩
  have hstop : ∀ i, MeasurableSet[hist i]
      {ω | ((stopAt core t r M0 hM ξ order ω : ℕ) : WithTop ℕ) ≤ (i : WithTop ℕ)} := by
    intro i
    have hset : {ω | ((stopAt core t r M0 hM ξ order ω : ℕ) : WithTop ℕ) ≤ (i : WithTop ℕ)} =
        (fun ω => (obsStep core t (heatLimit t) (r ω) (activeInverse (M0 ω) t (r ω)) order i
          (runAt core t r M0 hM ξ order ω i).obs 0).running) ⁻¹' {false} := by
      ext ω
      have hcoe : ((stopAt core t r M0 hM ξ order ω : ℕ) : WithTop ℕ) ≤ (i : WithTop ℕ) ↔
          stopAt core t r M0 hM ξ order ω ≤ i := by norm_cast
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hcoe, stopAt_le_iff, ← obsStep_running_indep core t (heatLimit t) (r ω)
        (activeInverse (M0 ω) t (r ω)) order i _ (residualAt core t r M0 hM ξ order i ω),
        ← runAt_obs_succ core t ht r hrpos M0 hM ξ order ω (hterminal ω) i]
      rfl
    rw [hset]
    have hmeas := measurable_obsStep_top (mα := hist i) core t (heatLimit t) order i hlpos
      (hB i) (hRhist i) (hgF0.mono (hF0hist i) le_rfl) (measurable_const (a := (0 : ℝ)))
    exact (Obs.measurable_running.comp hmeas) (measurableSet_singleton false)
  have hout : ∀ i, ∃ f : Ω → TrialOutcome, Measurable[hist i] f ∧
      ∀ ω, stopAt core t r M0 hM ξ order ω = i →
        outcomeAt core t r M0 hM ξ order ω = f ω := by
    intro i
    have hmeas := measurable_obsStep_top (mα := hist i) core t (heatLimit t) order i hlpos
      (hB i) (hRhist i) (hgF0.mono (hF0hist i) le_rfl) (measurable_const (a := (0 : ℝ)))
    refine ⟨_,Obs.measurable_outcome.comp hmeas,?_⟩
    intro ω hω
    have hf := (runAt_final_step core t r M0 hM ξ order ω).2.2
    rw [hω] at hf
    change (runAt core t r M0 hM ξ order ω (heatLimit t + 1)).obs.outcome =
      (obsStep core t (heatLimit t) (r ω) (activeInverse (M0 ω) t (r ω)) order i
        (runAt core t r M0 hM ξ order ω i).obs 0).outcome
    rw [hf,runAt_obs_succ core t ht r hrpos M0 hM ξ order ω (hterminal ω) i]
    unfold obsStep
    split_ifs <;> rfl
  refine ⟨{
    state := stateAt core t r M0 hM ξ order
    ridge := ridgeAt core t r M0 hM ξ order
    pivot := pivotAt core t r M0 hM ξ order
    residual := residualAt core t r M0 hM ξ order
    stop := stopAt core t r M0 hM ξ order
    outcome := outcomeAt core t r M0 hM ξ order
    history := H
    damping_adapted := hr0.mono (hF0hist 0)
    initial_active := stateAt_zero_active core t r M0 hM ξ order
    start_entries := stateAt_zero_entries core t r M0 hM ξ order
    start_ridge := ridgeAt_zero core t r M0 hM ξ order
    initial_inverse := stateAt_zero_inverse core t r M0 hM ξ order
    finite_stop := runAt_stop_le core t r M0 hM ξ order
    stopping := hstop
    running_budgets := fun k ω hk =>
      (runAt_successful_step core t r M0 hM ξ order ω k hk).1
    running_ridge := fun k ω hk =>
      (runAt_selected_pivot_properties core t ht r M0 hM ξ order ω k hk).1
    pivot_max := fun k ω hk =>
      (runAt_selected_pivot_properties core t ht r M0 hM ξ order ω k hk).2.2.2.2.2.1
    pivot_tie := fun k ω i hk hi =>
      (runAt_selected_pivot_properties core t ht r M0 hM ξ order ω k hk).2.2.2.2.2.2 i
        (hi.trans (runAt_selected_pivot_properties core t ht r M0 hM ξ order ω k hk).2.2.2.2.2.1)
    running_cap := fun k ω hk =>
      ⟨(runAt_selected_pivot_properties core t ht r M0 hM ξ order ω k hk).2.2.2.1,
        (runAt_selected_pivot_properties core t ht r M0 hM ξ order ω k hk).2.2.2.2.1⟩
    heat := fun k ω hk => runAt_heatTransition core t ht r M0 hM ξ order ω k
      (hterminal ω) hk
    ridge_rule := ?_
    done_iff := fun ω => (outcome_spec core t ht hl c K r hr M0 hM ξ order ω).1
    fail_reason := fun ω => (outcome_spec core t ht hl c K r hr M0 hM ξ order ω).2
    entries_adapted := fun k i j =>
      stronglyMeasurable_of_measurable' (hist k)
        (measurable_obs_H_entry (hist k) (hB k) i j)
    cross_adapted := ?_
    ridge_predictable := ?_
    pivot_predictable := fun k =>
      (pivotAt_measurable_top core t ht r M0 hM ξ order hterminal (hist k) k (hB k)
        (hRhist k)).mono le_rfl le_top
    residual_revealed := fun k => stronglyMeasurable_of_measurable' (hist (k + 1)) (hresHist k)
    outcome_measurable := Obs.measurable_outcome.comp (hA (heatLimit t + 1)) },
    fun k => rfl, fun ω i j => rfl, rfl, rfl, hout⟩
  · intro k ω hk
    have hs := (runAt_successful_step core t r M0 hM ξ order ω k (by omega)).2.2.2.2
    have hprev : (runAt core t r M0 hM ξ order ω (k + 1)).previousRidge =
        ridgeAt core t r M0 hM ξ order k ω := by
      rw [hs]
      rfl
    change chooseRidge (trialCross t (r ω) (stateAt core t r M0 hM ξ order (k + 1) ω))
      (leverageScale t) (runAt core t r M0 hM ξ order ω (k + 1)).previousRidge = _
    rw [hprev]
  · intro k
    have heq : (fun ω => trialCross t (r ω) (stateAt core t r M0 hM ξ order k ω)) =
        fun ω => obsCross core t (r ω) (runAt core t r M0 hM ξ order ω k).obs :=
      funext fun ω => runAt_trialCross_eq_obsCross core t ht r M0 hM ξ order ω
        (hterminal ω) k
    change StronglyMeasurable[hist k]
      (fun ω => trialCross t (r ω) (stateAt core t r M0 hM ξ order k ω))
    rw [heq]
    exact stronglyMeasurable_matrix (measurable_obsCross (mα := hist k) core t (hB k) (hRhist k))
  · intro k
    have heq : ridgeAt core t r M0 hM ξ order k =
        fun ω => obsRidge core t (r ω) (runAt core t r M0 hM ξ order ω k).obs :=
      funext fun ω => runAt_ridge_eq_obsRidge core t ht r M0 hM ξ order ω (hterminal ω) k
    change StronglyMeasurable[hist k] (ridgeAt core t r M0 hM ξ order k)
    rw [heq]
    exact stronglyMeasurable_of_measurable' (hist k)
      (measurable_obsRidge (mα := hist k) core t hlpos (hB k) (hRhist k))

theorem measurable_predicted {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*}
    [MeasurableSpace ι] [Nonempty ι] (core : Finset ι) (t c K : ℝ) (r : Ω → ι → ℂ)
    (M0 : Ω → Matrix ι ι ℝ) (ξ : ι → Ω → ℝ) (F0 : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (order : ι ≃ Fin (Fintype.card ι)) (ht : 0 < t)
    (hr : ∀ ω, BroadBounds c K (r ω))
    (hM : ∀ ω, (M0 ω).IsSymm) (hM0 : StronglyMeasurable[F0] M0)
    (hr0 : StronglyMeasurable[F0] r) (hξ : ∀ i, Measurable (ξ i)) (hF : F0 ≤ mΩ)
    (hterminal : ∀ ω (T : Finset ι), IsUnit
      (((M0 ω + Matrix.diagonal (fun i => ξ i ω)).submatrix
        (fun i : {i // i ∈ T} => (i : ι)) (fun i : {i // i ∈ T} => (i : ι))).det)) :
    ∀ k, Measurable (pivotAt core t r M0 hM ξ order k) := by
  have hrpos : ∀ ω i, 0 < (r ω i).im := fun ω i =>
    lt_of_lt_of_le (hr ω).1 ((hr ω).2 i).2.1
  have hrF0 : Measurable[F0] r := hr0.measurable
  have hgF0 : Measurable[F0] (fun ω => activeInverse (M0 ω) t (r ω)) :=
    measurable_activeInverse (mΩ := F0) (F0 := F0) t M0 r le_rfl hM0 hr0
  -- Ambient measurability of the observables.
  have hA : ∀ k, Measurable (fun ω => (runAt core t r M0 hM ξ order ω k).obs) :=
    runAt_obs_measurable_of core t ht r hrpos M0 hM ξ order hterminal (fun _ => mΩ)
      monotone_const (fun _ => hrF0.mono hF le_rfl) (fun _ => hgF0.mono hF le_rfl)
      (fun k hk => residualAt_measurable core t ht r M0 hM ξ order hterminal hξ k hk
        (hrF0.mono hF le_rfl))
  exact fun k =>
    (pivotAt_measurable_top core t ht r M0 hM ξ order hterminal mΩ k (hA k)
      (hrF0.mono hF le_rfl)).mono le_rfl le_top

end AndersonAC.S6
