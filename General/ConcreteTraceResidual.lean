module

public import General.ConcreteTracePhysical
public import General.ConcreteContinuation

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Local residual tests suffice for the final diagonal estimate.
The cutoff is uniform in energies and in the history. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Program
open MeasureTheory Scales Split Sweep OAI.Anderson AndersonAC Filter
open scoped Matrix.Norms.L2Operator

variable {P : Law} {d m : ℕ} {K g Ch : ℝ} {W : Split P (rarity d)}
variable {T : ∀ j : Block d m g, PreScore j K} {U : Anchors d m g}

/-- On every successful final branch, the incoming state has its stage
bounds and the residual tiles pass the three local record checks. -/
def LocalResidual (R : Program W T U Ch) (E C H : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (R.states m ω).pending = ∅ →
    (∀ x, ω ∉ R.J.event ((m,2),x)) →
    let s := R.states m ω
    let B₀ := Potential.grid s.V - (E:ℂ) • 1
    ∃ r : s.live → ℂ, EntryWithRows B₀ s.live r (2*height g m) C ∧
      (Sweep.residual W g E ω s.live r).LocalPass (SplitSweep.onSites s.live) H

theorem residual_of_local (W : Split P (rarity d)) {C : ℝ} (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∀ g : ℝ, ∀ᶠ m : ℕ in atTop,
    ∀ {K Ch : ℝ} {T : ∀ j : Block d m g, PreScore j K} {U : Anchors d m g}
      (R : Program W T U Ch) (E : ℝ),
    R.LocalResidual E C H → R.Residual E C := by
  obtain ⟨B,hB,hpass⟩ := SplitSweep.success_physical d hC W.inputConstant_ge
  refine ⟨B,hB,?_⟩
  intro H hH g
  obtain ⟨t,ht,hs⟩ := hpass H hH
  filter_upwards [residual_small g ht,eventually_ge_atTop (1:ℕ)] with m hsmall hm
  intro K Ch T U R E hloc
  filter_upwards [hloc] with ω hw
  intro hp hok
  obtain ⟨r,hentry,hchecked⟩ := hw hp hok
  refine ⟨r,hentry.toEntry,?_⟩
  intro D he h h₀ hξ
  exact hs D hm h hsmall h₀ (hentry.startRows he) hξ
    (SplitSweep.split_hops W ω g E _ r (residualInput W g ω) (2*height g m) (1/2)) hentry.metric hchecked

theorem diagonal_of_local (W : Split P (rarity d)) {C : ℝ} (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∀ g : ℝ, 0 < g → g ≤ 1/2 → ∀ᶠ m : ℕ in atTop,
    ∀ {K Ch : ℝ} {T : ∀ j : Block d m g, PreScore j K} {U : Anchors d m g}
      (R : Program W T U Ch) (E : ℝ),
    (∀ ω, Fintype.card (Torus d m) ≤ 2 * (R.states m ω).live.card) →
    R.LocalResidual E C H → R.diagonal E (residualBounds hC) := by
  obtain ⟨B,hB,hres⟩ := residual_of_local W hC
  refine ⟨B,hB,?_⟩
  intro H hH g hg hs
  filter_upwards [hres H hH g,diagonal_of_residual hC g hg hs] with m hr hd
  intro K Ch T U R E hsize hloc
  exact hd R E hsize (hr R E hloc)

end Anderson.Scheduling.Schedule.Program
