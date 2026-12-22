module

public import General.ConcreteTraceResidual
public import General.ConcreteProgramMixed

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Local residual tests on the replay with adaptive clearing. No
conditional independence between different sweeps is used here. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Sweep OAI.Anderson AndersonAC Filter
open scoped Matrix.Norms.L2Operator

variable {P : Law} {d m : ℕ} {K g : ℝ} (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

def LocalResidual (E C H : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (states W T U J R m ω).pending = ∅ →
    (∀ x, ω ∉ J.event ((m,2),x)) →
    let s := states W T U J R m ω
    let B₀ := Potential.grid s.V - (E:ℂ) • 1
    ∃ r : s.live → ℂ, EntryWithRows B₀ s.live r (2*height g m) C ∧
      (Sweep.residual W g E ω s.live r).LocalPass (SplitSweep.onSites s.live) H

def Residual (E C : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (states W T U J R m ω).pending = ∅ →
    (∀ x, ω ∉ J.event ((m,2),x)) →
    let s := states W T U J R m ω
    let B₀ := Potential.grid s.V - (E:ℂ) • 1
    ∃ r : s.live → ℂ, Entry B₀ s.live r (2*height g m) C ∧
      let D := Sweep.residual W g E ω s.live r
      (D.base Finset.univ).g = (activeState B₀ s.live r (2*height g m)).g →
      D.Physical C → D.Start →
      (∀ i, |D.ξ i| ≤ W.inputConstant * S45.logFactor D.t ^2 * Real.sqrt D.t) →
      D.Successful

theorem residual_of_local {C : ℝ} (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∀ g : ℝ, ∀ᶠ m : ℕ in atTop,
    ∀ {K : ℝ} (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
      (J : Journal d m) (R : Record d m) (E : ℝ),
    LocalResidual W T U J R E C H → Residual W T U J R E C := by
  obtain ⟨B,hB,hpass⟩ := SplitSweep.success_physical d hC W.inputConstant_ge
  refine ⟨B,hB,?_⟩
  intro H hH g
  obtain ⟨t,ht,hs⟩ := hpass H hH
  filter_upwards [residual_small g ht,eventually_ge_atTop (1:ℕ)] with m hsmall hm
  intro K T U J R E hloc
  filter_upwards [hloc] with ω hw
  intro hp hok
  obtain ⟨r,hentry,hchecked⟩ := hw hp hok
  refine ⟨r,hentry.toEntry,?_⟩
  intro D he h h₀ hξ
  exact hs D hm h hsmall h₀ (hentry.startRows he) hξ
    (SplitSweep.split_hops W ω g E _ r (residualInput W g ω) (2*height g m) (1/2))
    hentry.metric hchecked

set_option maxHeartbeats 1500000 in
theorem diagonal_of_residual {C : ℝ} (hC : 1 ≤ C) (g : ℝ) (hg : 0 < g) (hs : g ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop,
    ∀ {K : ℝ} (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
      (J : Journal d m) (R : Record d m) (E : ℝ),
    2 ≤ d → d ≤ startDepth g → 4*startDepth g ≤ m →
    Residual W T U J R E C → endControl W T U J R E (residualBounds hC) := by
  obtain ⟨t₀,ht₀,hfin⟩ := residual_diagonal hC
  filter_upwards [residual_small g ht₀] with m hsmall
  intro K T U J R E hd hk hm hpass
  filter_upwards [hpass,tracks W T U J R hd hg hk hm,W.terminal_inverses (ranks capacity) d m hg E,
    W.exact_matrix (ranks capacity) d m g] with ω hw htrack hi hH
  intro hp hok
  obtain ⟨r,hentry,hclose⟩ := hw hp hok
  let s := states W T U J R m ω
  let B := W.physical d m g ω - (E:ℂ) • 1
  let D := Sweep.residual W g E ω s.live r
  have hsymm := W.physical_symm d m g ω
  have hh := SolS9.periodicHamiltonian_isHermitian_proof d m (g*P.R) (W.trueConfig d m ω)
  rw [hH] at hh
  have hbs : B.IsSymm := hsymm.sub (Matrix.isSymm_one.smul _)
  have hbh : B.IsHermitian := hh.sub (by simp [Matrix.IsHermitian])
  have ht : 0 < height g m := by unfold height; positivity
  have hphys : D.Physical C := hentry.physical (by positivity) (by norm_num) hC hbs hbh _
  have he := residual_before (E := E) htrack hp
  have hstart : D.Start := hentry.start he
  have hsize := live_half W T U J R hd hg (by linarith) hk hm ω
  exact hfin _ _ E _ s.live r _ ht hsmall hsymm hh hi hsize hphys hstart
    (hclose (split_start_matrix he) hphys hstart (residual_envelope hg hs (by omega)))

theorem diagonal_of_local {C : ℝ} (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∀ g : ℝ, 0 < g → g ≤ 1/2 → ∀ᶠ m : ℕ in atTop,
    ∀ {K : ℝ} (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
      (J : Journal d m) (R : Record d m) (E : ℝ),
    2 ≤ d → d ≤ startDepth g → 4*startDepth g ≤ m →
    LocalResidual W T U J R E C H → endControl W T U J R E (residualBounds hC) := by
  obtain ⟨B,hB,hres⟩ := residual_of_local W hC
  refine ⟨B,hB,?_⟩
  intro H hH g hg hs
  filter_upwards [hres H hH g,diagonal_of_residual W hC g hg hs] with m hr hd
  intro K T U J R E hd' hk hm hloc
  exact hd T U J R E hd' hk hm (hr T U J R E hloc)

end Anderson.Scheduling.Schedule.Replay
