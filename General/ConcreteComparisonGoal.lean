module

public import General.ConcreteLayoutOrdinary
public import General.ConcreteTracePreparation

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The finite physical construction target. Quantifying over the
additional clearing condition lets the same two monitored sweeps be
combined with increasingly local sufficient criteria for clearing. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Sweep OAI.Anderson AndersonAC

variable {P : Law} {d m : ℕ} {S g : ℝ} (W : Split P (rarity d))
  (T : ∀ i : Block d m g, PreScore i S) (U : Anchors d m g)

def BranchGoal (E cP CP cL CL C₀ H q : ℝ) (After : Journal d m → Record d m → Prop) : Prop :=
  ∃ (J : Journal d m) (R : Record d m),
    mixed W J g S q ∧
    FinalCommit W T U J R E cP CP cL CL C₀ H S ∧
    OrdinaryCommit W T U J R E cP CP cL CL C₀ H S W.inputConstant ∧
    After J R

theorem BranchGoal.mono {W : Split P (rarity d)} {T : ∀ i : Block d m g, PreScore i S}
    {U : Anchors d m g} {E cP CP cL CL C₀ H q : ℝ} {F G : Journal d m → Record d m → Prop}
    (h : BranchGoal W T U E cP CP cL CL C₀ H q F)
    (h' : ∀ J R, F J R → G J R) : BranchGoal W T U E cP CP cL CL C₀ H q G := by
  obtain ⟨J,R,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨J,R,h₁,h₂,h₃,h' J R h₄⟩

/-- All the geometries that can be needed, including those reached
on a failed branch. Their existence is uniform in the live set. -/
def Covers (d m : ℕ) (g H : ℝ) : Prop :=
  ∀ j, startDepth g ≤ j → j ≤ m → ∀ L : Finset (Torus d m),
    Nonempty (StageBoxes d m j g H L)

/-- The clearing condition takes the state just after a sweep to the
next stage. The two monitored sweep commitments supply the other
parts of the stage transition. -/
def Clearing (E cP CP cL CL C₀ C M c B : ℝ) (J : Journal d m) (R : Record d m) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (states W T U J R m ω).pending = ∅ →
    (∀ x, ω ∉ J.event ((m,2),x)) →
    ∀ j, startDepth g ≤ j → j < m → ∀ (old sw : S78.Endpoint (Torus d m)) (r : Torus d m → ℂ),
    let t := level g j m
    let t' := level g (j+1) m
    let p := states W T U J R j ω
    Positioned p E t old r → InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ old r →
    (∀ i, cP ≤ (r i).im ∧ ‖r i‖ ≤ CP) →
    Positioned (middle W U J R j ω p) E t' sw r →
    Installed C t t' old sw r →
    ∃ (k : ℕ) (b : ℝ) (I : S78.AssemblyInput d m k t' b r), I.C = M ∧ I.c = c ∧ I.P = B ∧
      I.state 0 = sw ∧ Positioned (states W T U J R (j+1) ω) E t' (I.state (Fin.last k)) r

end Anderson.Scheduling.Schedule.Replay
