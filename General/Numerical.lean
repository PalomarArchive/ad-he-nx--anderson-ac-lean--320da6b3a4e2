module

public import General.TrialAssembly

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The finite obligations after choosing the split independently of
volume, energy and coupling. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Filter AndersonAC

/-- All estimates here concern individual trials, pending sets and
deterministic endpoints. The threshold may depend on the standardized law. -/
def NumericalTrials (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∀ W : Split P (Split.rarity d),
    ∃ Ch a c Clate t : ℝ, 1 ≤ Ch ∧ 0 < c ∧ 4*c ≤ a ∧ a ≤ Split.tagExponent d ∧
      0 ≤ Clate ∧ 0 < t ∧
    ∀ g : ℝ, 0 < g → g < t → ∃ b : S9.CertificateBounds,
      ∀ E ∈ OAI.Anderson.energyWindow d e₂, ∀ᶠ m : ℕ in atTop,
        ∃ (α : Type) (_ : MeasurableSpace α) (Q : Measure α), IsProbabilityMeasure Q ∧
          Nonempty (W.TrialPlan Q g E b Ch a c Clate m)

theorem NumericalTrials.construction {e₂ : ℝ} (h : NumericalTrials e₂) :
    History.Construction e₂ := by
  intro d hd P hm hv
  have hd' : 1 ≤ d := by omega
  obtain ⟨hp,hp'⟩ := Split.rarity_range hd'
  obtain ⟨W⟩ := has_split P hm hv _ hp hp'
  obtain ⟨Ch,a,c,Clate,t,hCh,hc,hca,ha,hClate,ht,hsmall⟩ := h d hd P hm hv W
  obtain ⟨u,hu,hu'⟩ := W.ready_small hd'
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Split.birthBudget hc hca)
  refine ⟨Ch,c,Clate,hCh,hc,hClate,fun N =>
    ⟨min (min t u) ((4:ℝ)⁻¹ ^ (max M N)),lt_min (lt_min ht hu) (by positivity),?_⟩⟩
  intro g hg hg'
  obtain ⟨⟨hgt,hgu⟩,hgn⟩ := (show (g < t ∧ g < u) ∧ g < (4:ℝ)⁻¹ ^ (max M N) from by
    simpa only [lt_min_iff] using hg')
  have hn := depth_growth _ hg hgn.le
  obtain ⟨b,hb⟩ := hsmall g hg hgt
  refine ⟨startDepth g,b,(le_max_right _ _).trans hn,fun E hE => ?_⟩
  filter_upwards [hb E hE,eventually_ge_atTop (4*startDepth g)] with m hx hm'
  obtain ⟨α,mα,Q,hQ,⟨T⟩⟩ := hx
  letI : MeasurableSpace α := mα
  letI : IsProbabilityMeasure Q := hQ
  exact ⟨Split.Experiment α (S78.Torus d m), inferInstance,
    ⟨T.run hg (hu' g hg hgu) hm' ha (hM _ ((le_max_left _ _).trans hn))⟩⟩

theorem NumericalTrials.propositionFive {e₂ : ℝ} (h : NumericalTrials e₂) : PropositionFive e₂ :=
  h.construction.propositionFive

theorem NumericalTrials.interval {e₂ : ℝ} (he : 0 < e₂) (h : NumericalTrials e₂) :
    IntervalClaim e₂ :=
  interval_of_propositionFive he h.propositionFive

theorem NumericalTrials.tup0035 {e₂ : ℝ} (he : 0 < e₂) (h : NumericalTrials e₂) : TUP0035 :=
  tup0035_of_propositionFive he h.propositionFive

end Anderson
