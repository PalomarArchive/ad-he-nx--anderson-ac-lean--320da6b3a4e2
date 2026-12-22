module

public import General.ConcreteTracePosition
public import General.ConcreteTraceEntrance
public import General.ConcreteTraceReplay

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The terminal local tests may use the complete incoming stage
invariant, including the nonlocal and sharp inverse form estimates. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Sweep OAI.Anderson AndersonAC Filter
open scoped Matrix.Norms.L2Operator

variable {P : Law} {d m : ℕ} {K g : ℝ} (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

def FinalTests (E cP CP cL CL C₀ H : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (states W T U J R m ω).pending = ∅ →
    (∀ x, ω ∉ J.event ((m,2),x)) →
    let p := states W T U J R m ω
    ∀ (s : S78.Endpoint (Torus d m)) (r : Torus d m → ℂ),
    Positioned p E (2*height g m) s r →
    InitialBounds d m (startDepth g) m (factor g) cP CP cL CL C₀ s r →
    (Sweep.residual W g E ω s.active (fun i => r i.val)).LocalPass
      (SplitSweep.onSites s.active) H

def FinalPosition (E cP CP cL CL C₀ : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (states W T U J R m ω).pending = ∅ →
    (∀ x, ω ∉ J.event ((m,2),x)) →
    ∃ (s : S78.Endpoint (Torus d m)) (r : Torus d m → ℂ),
      Positioned (states W T U J R m ω) E (2*height g m) s r ∧
      InitialBounds d m (startDepth g) m (factor g) cP CP cL CL C₀ s r

theorem final_scale (g : ℝ) (m : ℕ) :
    S78.stageScale (factor g) m m = 2*height g m := by
  rw [S78.stageScale,two_mul]
  rfl

theorem local_of_final {E cP CP cL CL C₀ H C : ℝ} (hC : CP ≤ C) (hc : 1/C ≤ cP)
    (hp : FinalPosition W T U J R E cP CP cL CL C₀)
    (ht : FinalTests W T U J R E cP CP cL CL C₀ H) :
    LocalResidual W T U J R E C H := by
  filter_upwards [hp,ht] with ω hs htest
  intro he hgood
  obtain ⟨s,r,hpos,hb⟩ := hs he hgood
  have hpass := htest he hgood s r hpos hb
  have hd := hpos.damped
  rw [← final_scale] at hd
  have hentry := entry_of_initial hd hpos.matrix hb hC hc
  rw [final_scale] at hentry
  have hall (A : Finset (Torus d m)) (ha : A = s.active) :
      ∃ r' : A → ℂ, EntryWithRows (Potential.grid (states W T U J R m ω).V - (E:ℂ) • 1)
          A r' (2*height g m) C ∧
        (Sweep.residual W g E ω A r').LocalPass (SplitSweep.onSites A) H := by
    subst A
    exact ⟨_,hentry,hpass⟩
  exact hall _ hpos.active.symm

end Anderson.Scheduling.Schedule.Replay
