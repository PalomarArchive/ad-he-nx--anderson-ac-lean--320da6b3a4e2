module

public import General.ConcreteTraceSplit
public import General.ConcreteDecaySplit
public import General.ConcreteContinuationStage

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A split sweep on a physical active block. The terminal metric and
hopping invariant are checked on the incoming state only. The physical
decay estimates give the needed bounds throughout each tile. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45 AndersonAC.S78 Scheduling
open scoped Matrix.Norms.L2Operator

def onSites {d m : ℕ} (A : Finset (Torus d m)) (x y : A) :=
  physicalDistance d m x.val y.val

def MetricBound {d m : ℕ} (A : Finset (Torus d m)) (t : ℝ) : Prop :=
  ∀ a b, physicalDistance d m a b / 2 - t ^ (-1.03 : ℝ) ≤
    terminalDistance (nnGraph d m) (Finset.univ \ A) a b

theorem success_physical (d : ℕ) {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∃ t₀ > 0,
    ∀ {m : ℕ} {A : Finset (Torus d m)} (D : SplitSweep A), 0 < m →
    D.Physical C → D.t < t₀ → D.Start →
    (∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t) →
    (∀ i, |D.ξ i| ≤ R * logFactor D.t ^ 2 * Real.sqrt D.t) →
    CT.Hops A D.S → MetricBound A D.t →
    D.LocalPass (onSites A) H → D.Successful := by
  obtain ⟨B,hB,hpass⟩ := success_of_local d hC hR
  obtain ⟨B₁,_,hshell⟩ := Physical.port_shell d
  obtain ⟨B₂,_,hfar⟩ := Physical.port_far_bound d hC
  refine ⟨max B (max B₁ B₂),hB.trans (le_max_left _ _),?_⟩
  intro H hH
  obtain ⟨hb,h₁,h₂⟩ := (show B ≤ H ∧ B₁ ≤ H ∧ B₂ ≤ H by
    simpa only [max_le_iff] using hH)
  obtain ⟨t,ht,hdone⟩ := hpass H hb
  refine ⟨min t 1,lt_min ht zero_lt_one,?_⟩
  intro m A D hm h hs h₀ hrow hξ hS hmet hloc
  obtain ⟨ht',ht1⟩ := lt_min_iff.mp hs
  exact hdone A D (onSites A) h ht' h₀ hrow hξ (hshell H h₁ m A)
    (hfar H h₂ h hm ht1.le hS hmet) hloc

theorem split_hops {d m : ℕ} {α : Type} [MeasurableSpace α] {P : Law} {p : ℝ}
    (W : Split P p) (ω : Split.Experiment α (Torus d m)) (g E : ℝ)
    (A : Finset (Torus d m)) (r : A → ℂ) (ξ : Torus d m → ℝ) (t θ : ℝ) :
    CT.Hops A (split (W.physical d m g ω - (E:ℂ) • 1) A r ξ t θ).S :=
  CT.schur_hops _ (CT.torus_hopping W ω g E) A Aᶜ (fun _ hy => Finset.mem_compl.mpr hy)

end Anderson.Sweep.SplitSweep

namespace Anderson.Sweep
open AndersonAC AndersonAC.S45 OAI.Anderson

variable {d m : ℕ}

/-- Only the incoming stage estimates used by the final pass. -/
structure EntryWithRows (B : CMat (Torus d m)) (A : Finset (Torus d m)) (r : A → ℂ)
    (t C : ℝ) : Prop extends Entry B A r t C where
  rows : ∀ i, (activeState B A r t).fourthRow t Finset.univ i ≤ rowCap t
  metric : SplitSweep.MetricBound A t

theorem entryWithRows_of_stage {n₀ j : ℕ} {u cP CP cL CL C₀ C : ℝ}
    {B : CMat (Torus d m)} {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}
    (hs : S78.IsDampedEndpoint s r (S78.stageScale u j m))
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active)
    (hb : S78.StageBounds d m n₀ j u cP CP cL CL C₀ s r)
    (hC : CP ≤ C) (hc : 1/C ≤ cP) :
    EntryWithRows B s.active (fun i => r i.val) (S78.stageScale u j m) C := by
  obtain ⟨_,he,hr⟩ := entry_of_stage hs hM hb hC hc
  exact ⟨he,hr,hb.2.2.2.2.2.1⟩

theorem EntryWithRows.startRows {B : CMat (Torus d m)} {A : Finset (Torus d m)}
    {r : A → ℂ} {t C : ℝ} (h : EntryWithRows B A r t C) {D : SplitSweep A}
    (he : (D.base Finset.univ).g = (activeState B A r t).g) :
    ∀ i, (D.base Finset.univ).fourthRow t Finset.univ i ≤ rowCap t := by
  intro i
  rw [State.fourthRow,State.h,he]
  exact h.rows i

end Anderson.Sweep
