module

public import General.ConcreteProgramPreparation
public import General.ConcreteProgramCells
public import AndersonAC.AgentS78.Construction.ClearingTrialReindex

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional stopped-trial tail on the actual finite-volume sample
space. One threshold works for all live sets, cores, damping fields,
histories, and all positive branch-conditioned laws. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History CT
open Filter Topology AndersonAC.AgentS78.TrialReindex
open scoped ENNReal Classical
set_option maxHeartbeats 2600000

variable {P : Law} {d m : ℕ} {g H c K C : ℝ} {qlag : ℝ → ℝ} (W : Split P (rarity d))

theorem localization_le (d : ℕ) {c : ℝ} (hc : 0 < c) : SolS6.localizationRate d c ≤ c := by
  let a := 4 * (1 + 2 * (d:ℝ))
  have ha : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h := Real.log_le_sub_one_of_pos
    (show 0 < 1 + c/a by have := zero_lt_one.trans_le ha; positivity)
  have he : c/a ≤ c := div_le_self hc.le ha
  change Real.log (1 + c/a) ≤ c
  linarith

theorem heat_tails (hd : 3 ≤ d) (hc : 0 < c) (hK : 1 ≤ K) (hCK : c ≤ K)
    (hlag : Tendsto qlag (𝓝[>] 0) (𝓝 0)) :
    ∃ t₀ > 0, ∀ m : ℕ, ∀ t, t ≤ t₀ → HeatTail W m c K qlag (S6.clearingExponent d) t := by
  let a := SolS6.localizationRate d c
  have ha : 0 < a := (SolS6.localization_rate_bound d c hc).1
  have hab : a ≤ c := localization_le d hc
  let L := trialBudget W.C c K d
  have hL (t : ℝ) : K ≤ L t :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨t₀,ht₀,hprep⟩ :=
    Adaptive.preparation_slow d hd a K 9 ha hK (hab.trans hCK) (by norm_num)
      L hL (Slow.budget _ _ _ _) qlag hlag
  refine ⟨t₀/2,half_pos ht₀,?_⟩
  intro m u hu t ht htu μ _ U B r G order q ell h₁ h₂ hb hstart hin
  let e := Fintype.equivFin U
  have hloc := trialLocalInput_map e q μ d a (L t) 9 (physicalDist U) (collapsed q) ell hin
  have hsmall : t < t₀ := (htu.trans hu).trans_lt (half_lt_self ht₀)
  refine hprep μ _ _ t _ _ _ (mapTrial e q) _ _ _ ht hsmall ?_ ?_ ?_ ?_ ?_ hloc
  · rwa [Finset.card_map]
  · rwa [Finset.card_map]
  · intro ω
    refine ⟨ha,fun x => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := (hb ω).2 (e.symm x)
    exact ⟨h₁,hab.trans h₂,h₃⟩
  · intro ω x
    refine le_of_eq_of_le ?_ (hstart.1 ω (e.symm x))
    simp only [S6.fourthRow, S6.scaledInverse, Matrix.smul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm
      (fun y => ‖(Real.sqrt t:ℂ) • G ω (e.symm x) y‖ ^ 4)
  · exact fun ω x => hstart.2 ω (e.symm x)

theorem mixed_small (hd : 3 ≤ d) (hc : 0 < c) (hK : 1 ≤ K) (hCK : c ≤ K)
    (hlag : Tendsto qlag (𝓝[>] 0) (𝓝 0)) :
    ∃ t₀ > 0, ∀ g, 0 < g → g ≤ 1/2 → 9 ≤ startDepth g →
    ∀ m : ℕ, 4*startDepth g ≤ m → initial g m ≤ t₀ →
    ∀ {H C : ℝ} {T : ∀ b : Block d m g, PreScore b H} {V : Anchors d m g}
      {J : Journal d m} {D : ∀ j, Torus d m → Trials d m (level g j m)}
      {replacement : ℕ → Sample d m → Torus d m → ℝ},
    (∀ i, J.cells W g C i ∨ ClearingCells W T V J D replacement c K qlag i) →
    mixed W J g C (S6.clearingExponent d) := by
  obtain ⟨t,ht,htail⟩ := heat_tails W hd hc hK hCK hlag
  have hu := pivotScale_pos d hc hCK
  refine ⟨min Metric.smallLevel (min t (pivotScale d c K / 2)),
    lt_min Metric.smallLevel_pos (lt_min ht (half_pos hu)),?_⟩
  intro g hg hs hn m hm ht H C T V J D replacement h
  obtain ⟨hsmall,hrest⟩ := le_min_iff.mp ht
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hrest
  exact mixed_of_clearing h (by omega) hg hs hn hm hsmall hc
    (h₂.trans_lt (half_lt_self hu)) (htail m _ h₁)

end Anderson.Scheduling.Schedule.Replay
