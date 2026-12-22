module

public import General.LaneExit
public import General.ConcreteDecayLog
public import General.FirstPieces

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Prefixes of the three chronological lanes. Scripts are total functions,
with free choices beyond the current cutoff. Extension preserves all
earlier event sets, inspection rules and numerical replacements.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set Function AndersonAC.S78
open scoped Classical

variable {P : Law} {d m j a b s : ℕ} {u : Fin 3} {g H C E K : ℝ}
variable {W : Split P (rarity d)} {U : Anchors d m g}

def emptyTrials (d m : ℕ) (t : ℝ) : Trials d m t where
  K := Empty
  countable := inferInstance
  domain := Empty.elim
  measurable := fun i => Empty.elim i
  disjoint := fun i => Empty.elim i
  U := Empty.elim
  B := fun i => Empty.elim i
  r := fun i => Empty.elim i
  G := fun i => Empty.elim i
  order := fun i => Empty.elim i
  q := fun i => Empty.elim i

structure Script (d m : ℕ) (g : ℝ) where
  J : Journal d m
  D : ∀ j, Torus d m → Trials d m (level g j m)
  replaceAt : ℕ → Sample d m → Torus d m → ℝ

namespace Script

def empty (d m : ℕ) (g : ℝ) : Script d m g :=
  ⟨⟨fun _ => ∅,fun _ => MeasurableSet.empty⟩,fun _ _ => emptyTrials _ _ _,fun _ _ _ => 0⟩

def R (X : Script d m g) := trialRecord X.D X.replaceAt

structure Keeps (X Y : Script d m g) (a : ℕ) : Prop where
  events : ∀ i < a, Y.J.event (decode d m i) = X.J.event (decode d m i)
  trials : ∀ j, ∀ x : Torus d m, atSite j 1 x < a → Y.D j x = X.D j x
  values : ∀ k, laneEnd d m (k+1) 0 ≤ a → Y.replaceAt k = X.replaceAt k

variable {X Y Z : Script d m g}

theorem Keeps.shorten (h : X.Keeps Y b) (ha : a ≤ b) : X.Keeps Y a :=
  ⟨fun i hi => h.events i (hi.trans_le ha),fun j x hx => h.trials j x (hx.trans_le ha),
    fun k hk => h.values k (hk.trans ha)⟩

theorem Keeps.trans (h : X.Keeps Y a) (k : Y.Keeps Z a) : X.Keeps Z a :=
  ⟨fun i hi => (k.events i hi).trans (h.events i hi),
    fun j x hx => (k.trials j x hx).trans (h.trials j x hx),
    fun l hl => (k.values l hl).trans (h.values l hl)⟩

theorem Keeps.chain (h : X.Keeps Y a) (k : Y.Keeps Z b) (ha : a ≤ b) :
    X.Keeps Z a := h.trans (k.shorten ha)

theorem Keeps.refl (X : Script d m g) (a : ℕ) : X.Keeps X a :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Keeps.flag (h : X.Keeps Y a) (j : ℕ) (l : Fin 3) (x : Torus d m)
    (hx : atSite j l x < a) : Y.J.event ((j,l),x) = X.J.event ((j,l),x) := by
  simpa only [atSite,Equiv.apply_symm_apply] using h.events _ hx

variable (X) (a : ℕ)

def write (F : ℕ → Set (Sample d m)) (hf : ∀ i, MeasurableSet (F i)) : Journal d m where
  event x := if (decode d m).symm x < a then X.J.event x else F ((decode d m).symm x)
  known x := by split <;> first | exact X.J.known x | exact hf _

variable {X a}
theorem write_before (F : ℕ → Set (Sample d m)) (hf : ∀ i, MeasurableSet (F i)) {i : ℕ}
    (hi : i < a) : (X.write a F hf).event (decode d m i) = X.J.event (decode d m i) := by
  simp [write,hi]

theorem write_after (F : ℕ → Set (Sample d m)) (hf : ∀ i, MeasurableSet (F i)) {i : ℕ}
    (hi : a ≤ i) : (X.write a F hf).event (decode d m i) = F i := by
  simp [write,not_lt.mpr hi]

def blank (X : Script d m g) (a : ℕ) : Script d m g :=
  {X with J := X.write a (fun _ => ∅) (fun _ => MeasurableSet.empty)}

theorem blank_keeps (X : Script d m g) (a : ℕ) : X.Keeps (X.blank a) a :=
  ⟨fun _ hi => write_before (X := X) (fun _ => ∅) (fun _ => MeasurableSet.empty) hi,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem blank_event (h : (X.blank a).Keeps Y b) {i : ℕ} (hi : a ≤ i) (hi' : i < b) :
    Y.J.event (decode d m i) = ∅ :=
  (h.events i hi').trans (write_after (X := X) (fun _ => ∅) (fun _ => MeasurableSet.empty) hi)

def finalLane (X : Script d m g) {L : Pieces d m j (laneStart d m s u) g}
    (D : Lane W U H C s u L) : Script d m g :=
  { X with J := X.write (laneStart d m s u) D.event D.event_known }

theorem finalLane_keeps (X : Script d m g) {L : Pieces d m j (laneStart d m s u) g}
    (D : Lane W U H C s u L) : X.Keeps (X.finalLane D) (laneStart d m s u) :=
  ⟨fun _ hi => write_before (X := X) D.event D.event_known hi,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem finalLane_written (X : Script d m g) {L : Pieces d m j (laneStart d m s u) g}
    (D : Lane W U H C s u L) : D.written (X.finalLane D).J :=
  fun _ hi _ => write_after (X := X) D.event D.event_known hi

variable {L : Pieces d m j (laneStart d m (j+1) 0) g}

def ordinaryLane (X : Script d m g) (D : Lane W U H C (j+1) 0 L) : Script d m g :=
  { X.finalLane D with replaceAt := Function.update X.replaceAt j D.replaceAt }

theorem ordinary_keeps (X : Script d m g) (D : Lane W U H C (j+1) 0 L) :
    X.Keeps (X.ordinaryLane D) (laneStart d m (j+1) 0) := by
  refine ⟨fun _ hi => write_before (X := X) D.event D.event_known hi,fun _ _ _ => rfl,?_⟩
  intro k hk
  have hn : k ≠ j := by
    rintro rfl
    have hh := lane_bounds (k+1) 0 (0 : Torus d m)
    exact (hh.1.trans_lt hh.2).not_ge hk
  exact Function.update_of_ne hn _ _

theorem ordinary_written {D : Lane W U H C (j+1) 0 L}
    (h : (X.ordinaryLane D).Keeps Y (laneEnd d m (j+1) 0)) :
    D.written Y.J ∧ Y.R.replacement j = D.replaceAt := by
  refine ⟨fun i hi hi' => (h.events i hi').trans (write_after (X := X) D.event D.event_known hi),?_⟩
  exact (h.values j le_rfl).trans (Function.update_self _ _ _)

end Script
end Anderson.Scheduling.Schedule.Replay
