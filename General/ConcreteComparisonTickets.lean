module

public import General.ConcreteComparisonAdmission
public import General.ConcreteProgramTail
public import General.ConcreteTraceHeat

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Local finite construction target. It asks for monitored commits,
physical stopped trials and agreement of each successful trial with
its particular physical state before removal. The inspection counts,
decay, changes, starting comparisons and probability bounds are derived. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Sweep OAI.Anderson AndersonAC

variable {P : Law} {d m : ℕ} {S g : ℝ} (W : Split P (rarity d))
  (T : ∀ i : Block d m g, PreScore i S) (U : Anchors d m g)
  (E cP CP cL CL C₀ C : ℝ)

def LinkedAt (hd : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g) (hm : 4*startDepth g ≤ m)
    (j : ℕ) (hj : startDepth g ≤ j) (hjm : j < m) (J : Journal d m) (R : Record d m) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∀ (old sw : S78.Endpoint (Torus d m)) (r : Torus d m → ℂ),
    let t := level g j m
    let t' := level g (j+1) m
    let p := states W T U J R j ω
    let X := Metric.route W T U J R ω hd hg hk hm hj hjm
    Positioned p E t old r → InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ old r →
    (∀ i, cP ≤ (r i).im ∧ ‖r i‖ ≤ CP) →
    Positioned (middle W U J R j ω p) E t' sw r →
    Installed C t t' old sw r →
    ∀ a : Fin X.lane.length,
      HeatReady t' (X.state E t' r sw a.castSucc) r →
      Metric.Linked ω (X.phase a.castSucc) (X.phase a.succ) t' r (X.state E t' r sw a.castSucc)

def LinkedStages (hd : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g) (hm : 4*startDepth g ≤ m)
    (J : Journal d m) (R : Record d m) : Prop :=
  ∀ j hj hjm, LinkedAt W T U E cP CP cL CL C₀ C hd hg hk hm j hj hjm J R

def Tickets (H c K : ℝ) (qlag : ℝ → ℝ)
    (hd : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g) (hm : 4*startDepth g ≤ m) : Prop :=
  ∃ (J : Journal d m) (D : ∀ j, Torus d m → Trials d m (level g j m))
      (replacement : ℕ → Sample d m → Torus d m → ℝ),
    let R := trialRecord D replacement
    (∀ i, J.cells W g S i ∨ ClearingCells W T U J D replacement c K qlag i) ∧
    FinalCommit W T U J R E cP CP cL CL C₀ H S ∧
    OrdinaryCommit W T U J R E cP CP cL CL C₀ H S W.inputConstant ∧
    LinkedStages W T U E cP CP cL CL C₀ C hd hg hk hm J R

end Anderson.Scheduling.Schedule.Replay

namespace Anderson
open MeasureTheory Scales Scheduling Filter Topology AndersonAC
open OAI.Anderson Split Sweep
open Scheduling.Schedule

def TicketBranches (e₂ : ℝ) : Prop :=
  ∀ (d : ℕ) (hd : 3 ≤ d), ∀ P : Law, P.mean = 0 → P.variance = 1 →
  ∀ W : Split P (rarity d), ∀ A p a cP CP cL CL C₀ C H S : ℝ,
  1 ≤ A → 0 < p → 0 < a → 0 < cP → cP ≤ CP → 0 < cL → 0 < CL → 0 < C₀ →
  2 ≤ C → CP ≤ C → 1/C ≤ cP → CL ≤ C → 1 ≤ H → 10*H ≤ S → 4*A ≤ S →
  ∃ (c K : ℝ) (qlag : ℝ → ℝ) (t₀ : ℝ) (N : ℕ), 0 < c ∧ 1 ≤ K ∧ c ≤ K ∧
  Tendsto qlag (𝓝[>] 0) (𝓝 0) ∧ 0 < t₀ ∧
  ∀ {g : ℝ} {m : ℕ} (hg : 0 < g), g ≤ 1/2 → ∀ (hn : max 9 (max d N) ≤ startDepth g)
    (hm : 4*startDepth g ≤ m), initial g m < t₀ → initial g m ≤ Replay.Metric.smallLevel →
    CanRepair W (2*d) g S → Replay.Covers d m g H → Replay.ChargeBound d m C →
  ∀ E ∈ energyWindow d e₂, ∀ (r : ℂ) (T : ∀ i : Block d m g, PreScore i S)
      (U : Anchors d m g), Prepared W A E p a r T →
    Replay.Tickets W T U E cP CP cL CL C₀ C H c K qlag (by omega) hg (by omega) hm

end Anderson
