module

public import General.ConcreteTraceReady
public import General.ScriptSame
public import General.ConcreteDecayDuring

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Local statement for a single clearing address. Its inputs depend
only on the old potential, the just completed ordinary sweep, and
earlier clearing decisions. The corresponding terms are consequently
unchanged when a script is extended past this address. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Script
open MeasureTheory Scales Split AndersonAC S78
open scoped Classical

variable {P : Law} {d m j : ℕ} {S g E cP C : ℝ} (W : Split P (rarity d))
  (T : ∀ i : Block d m g, PreScore i S) (U : Anchors d m g) (X : Script d m g)

def live (j : ℕ) (z : Torus d m) (ω : Sample d m) : Sites d m :=
  Metric.current W T U X.J X.R j (atSite (j+1) 1 z) ω

def values (j : ℕ) (z : Torus d m) (ω : Sample d m) (i : Torus d m) : ℝ :=
  if i ∈ live W T U X j z ω then (interim W T U X j ω).V i else g * W.sample (ω.2 i)

def Agrees (E cP C : ℝ) (j : ℕ) (z : Torus d m) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    z ∉ bad X.J (j+1) ω →
    (Metric.group (j+1) (interim W T U X j ω).pending z).Nonempty →
    let p := play W T U X j ω
    let L := live W T U X j z ω
    let V := values W T U X j z ω
    let a := fun S => heatRef S p.live E (level g j m) C p.V
    goodHeat cP C (level g (j+1) m) heatLag (a L) (heatMatrix L E V) →
    let D := X.D (j+1) z
    ∃ k, ω ∈ D.domain k ∧ D.U k = L ∧ (D.B k).Nonempty ∧
      (∀ b : D.U k, b ∈ D.B k ↔ b.val ∈ Metric.group (j+1) (interim W T U X j ω).pending z) ∧
      D.r k ω = a (D.U k) ∧
      D.G k ω = S6.activeInverse (heatMatrix (D.U k) E V) (level g (j+1) m) (a (D.U k)) ∧
      (D.q k).outcome ω = .done ∧ Metric.Located (D.q k) ω (j+1) ∧
      ∀ l < (D.q k).stop ω, (D.q k).residual l ω =
        W.reveal.clearing g (j+1-startDepth g) (seeds ((D.q k).pivot l ω).val ω)

end Anderson.Scheduling.Schedule.Replay.Script
