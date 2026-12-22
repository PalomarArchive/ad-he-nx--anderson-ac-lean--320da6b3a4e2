module

public import General.ConcreteTraceOrigin

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Assemble a countable family of fixed-set stopped trials into the
single journal entry of a clearing representative. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split AndersonAC S78
open scoped Classical

variable {P : Law} {d m j n : ℕ} {S g E cP C : ℝ} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g} {X : Script d m g}
  {b : Piece d m (j+1) n g} {L : Pieces d m (j+1) n g}

structure Individual (o : Origin W T U X j b) (z : Torus d m) (E C : ℝ) where
  r : Sample d m → b.live → ℂ
  G : Sample d m → Matrix b.live b.live ℂ
  order : b.live ≃ Fin (Fintype.card b.live)
  q : S6.StoppedTrial (Ω := Sample d m) (o.B z) (level g (j+1) m) r G order

namespace Current
variable (o : ∀ k, Origin W T U X j (L.cell k)) (z : Torus d m) (E cP C : ℝ)

abbrev Chosen := {k : L.Key // ((o k).accept z E cP C).Nonempty}

def trials (I : ∀ k : Chosen o z E cP C, Individual (o k.val) z E C)
    (hg : 0 < g) (hC : 0 < C) : Trials d m (level g (j+1) m) where
  K := Chosen o z E cP C
  countable := inferInstance
  domain := fun k => (o k.val).accept z E cP C
  measurable := fun k => info.ambient _ ((o k.val).accept_known z E cP C hg hC)
  disjoint := by
    intro k l hne
    exact Disjoint.mono ((o k.val).accept_sub z E cP C) ((o l.val).accept_sub z E cP C)
      (L.separate (fun he => hne (Subtype.ext he)))
  U := fun k => (L.cell k.val).live
  B := fun k => (o k.val).B z
  r := fun k => (I k).r
  G := fun k => (I k).G
  order := fun k => (I k).order
  q := fun k => (I k).q

end Current
end Anderson.Scheduling.Schedule.Replay
