module

public import General.Chronology

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Inject the preliminary, ordinary and clearing births into the
joint chronological process, preserving their recorded scales. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78
open scoped Classical

variable {d m : ℕ} {g H : ℝ} (U : Anchors d m g)
variable (T : ∀ j : Block d m g, PreScore j H)
variable (B : BirthProcess (Sample d m)) (h : blocks d m g (count d m g) ≤ B.history 0)
variable (slot : BirthLabel (Torus d m) → ℕ)

def place (U : Anchors d m g) (slot : BirthLabel (Torus d m) → ℕ)
    (a : BirthLabel (Torus d m)) : ℕ :=
  if he : ∃ j, U.label j false = a then number he.choose else count d m g + slot a

theorem place_early (j : Block d m g) : place U slot (U.label j false) = number j := by
  have he : ∃ i, U.label i false = U.label j false := ⟨j,rfl⟩
  rw [place,dif_pos he,(U.label_inj he.choose_spec).1]

theorem place_inj (hi : Function.Injective slot) : Function.Injective (place U slot) := by
  intro a b hab
  unfold place at hab
  split at hab <;> split at hab
  · rename_i h₁ h₂
    exact h₁.choose_spec.symm.trans ((congrArg (fun j => U.label j false) (number_inj hab)).trans
      h₂.choose_spec)
  · rename_i h₁ _
    have hl : number h₁.choose < count d m g := (Fintype.equivFin _ _).isLt
    omega
  · rename_i _ h₂
    have hl : number h₂.choose < count d m g := (Fintype.equivFin _ _).isLt
    omega
  · exact hi (Nat.add_left_cancel hab)

theorem place_scale (hs : ∀ a, B.scale (slot a) = a.scale) (a : BirthLabel (Torus d m)) :
    (joined T B h).scale (place U slot a) = a.scale := by
  unfold place
  split
  · rename_i he
    have hl : number he.choose < count d m g := (Fintype.equivFin _ _).isLt
    have hh := congrArg BirthLabel.scale he.choose_spec
    simp only [joined,if_pos hl]
    exact hh
  · rw [joined_scale,hs]

def occurrence (a : BirthLabel (Torus d m)) : Set (Sample d m) :=
  (joined T B h).event (place U slot a)

theorem occurrence_early (j : Block d m g) :
    occurrence U T B h slot (U.label j false) = (T j).rejected := by
  rw [occurrence,place_early,joined_early]

theorem occurrence_later (a : BirthLabel (Torus d m)) (ha : ∀ j, U.label j false ≠ a) :
    occurrence U T B h slot a = B.event (slot a) := by
  rw [occurrence,place,dif_neg (not_exists.mpr ha),joined_event]

theorem occurrence_measurable (a : BirthLabel (Torus d m)) :
    MeasurableSet (occurrence U T B h slot a) :=
  (joined T B h).history.le _ _ ((joined T B h).adapted _)

theorem first_birth {C : ℝ} (hd : 1 ≤ d) (hm : 0 < m) (hc : (d:ℝ) ≤ C)
    {ω : Sample d m} {x : Torus d m} (hp : x ∈ (firstState T ω).pending) :
    History.freshMark C (occurrence U T B h slot) (startDepth g+1) x ω :=
  U.born hd hm hc T _ (fun j => (occurrence_early U T B h slot j).symm.subset) hp

end Anderson.Scheduling
