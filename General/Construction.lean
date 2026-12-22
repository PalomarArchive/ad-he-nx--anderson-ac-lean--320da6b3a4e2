module

public import General.ScriptSame
public import General.ConcreteLayoutLaneFinal
public import General.ConcreteComparisonTickets

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Chronological induction over ordinary, clearing and final lanes.
A certificate for an earlier stage is required to hold for every
extension that agrees with the script up to its cutoff. This lets
the later stages be chosen after all earlier observations.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set Function AndersonAC.S78
open scoped Classical
set_option maxHeartbeats 1500000

variable {P : Law} {d m j a b : ℕ} {g H S E C cP CP cL CL C₀ c K : ℝ} {qlag : ℝ → ℝ}
variable {W : Split P (rarity d)} {U : Anchors d m g} {T : ∀ i : Block d m g, PreScore i S}

structure Parameters (W : Split P (rarity d)) (T : ∀ i : Block d m g, PreScore i S)
    (U : Anchors d m g) where
  E : ℝ
  cP : ℝ
  CP : ℝ
  cL : ℝ
  CL : ℝ
  C₀ : ℝ
  C : ℝ
  H : ℝ
  c : ℝ
  K : ℝ
  qlag : ℝ → ℝ
  hd : 2 ≤ d
  hg : 0 < g
  hs : g ≤ 1/2
  hk : d ≤ startDepth g
  hm : 4*startDepth g ≤ m
  large : 0 < C
  lower : 1/C ≤ cP
  room : 10*H ≤ S
  cover : Covers d m g H
  retry : CanRepair W (2*d) g S

namespace Parameters
open Script
variable (p : Parameters W T U)

def valid (X : Script d m g) (i : ℕ) :=
  X.J.cells W g S i ∨ ClearingCells W T U X.J X.D X.replaceAt p.c p.K p.qlag i

def installed (X : Script d m g) (j : ℕ) :=
  ∀ ω, Lane.Installed W U X.J X.R ω (play W T U X j ω) j p.E p.cP p.CP p.cL p.CL p.C₀ p.H S

def linked (X : Script d m g) (j : ℕ) (hj : startDepth g ≤ j) (hjm : j < m) :=
  LinkedAt W T U p.E p.cP p.CP p.cL p.CL p.C₀ p.C p.hd p.hg p.hk p.hm j hj hjm X.J X.R

/-- All flags and trials through the indicated point have been installed.
The pending mask is part of the measurable partition of the current stage. -/
def Built (j a : ℕ) : Prop :=
  ∃ (X : Script d m g) (L : Pieces d m j a g),
    L.describes (play W T U X j) ∧ L.remembers X.J ∧
    ∀ Y, X.Keeps Y a →
      (∀ i < a, p.valid Y i) ∧
      ∀ k, startDepth g ≤ k → k < j →
        p.installed Y k ∧ ∀ hk hkm, p.linked Y k hk hkm

/-- A clearing starts after the ordinary jobs have been processed. The
previous live set, its incoming potential and all observations are
retained. Only the current clearing interval may be assigned. -/
def ClearingStep (j : ℕ) : Prop :=
  ∀ (hj : startDepth g ≤ j) (hjm : j < m) (X : Script d m g)
    (M : Pieces d m (j+1) (laneStart d m (j+1) 1) g),
    M.describes (interim W T U X j) → M.remembers X.J → Lane.carries M (play W T U X j) →
    ∃ (Z : Script d m g) (N : Pieces d m (j+1) (laneEnd d m (j+1) 1) g),
      X.Keeps Z (laneStart d m (j+1) 1) ∧ N.describes (play W T U Z (j+1)) ∧ N.remembers Z.J ∧
      ∀ Y, Z.Keeps Y (laneEnd d m (j+1) 1) →
        (∀ i, laneStart d m (j+1) 1 ≤ i → i < laneEnd d m (j+1) 1 → p.valid Y i) ∧
        p.linked Y j hj hjm

theorem start (a : ℕ) : p.Built (startDepth g) a := by
  let X := Script.empty d m g
  obtain ⟨L,hL,hj⟩ :=
    initial_pieces T p.hd p.hg (by linarith [p.hs]) p.hk p.hm W U X.J X.R
      (a := a) (fun _ _ => rfl)
  refine ⟨X,L,hL,hj,fun Y he => ⟨?_,fun _ _ _ => by omega⟩⟩
  exact fun i hi => Or.inl (Y.J.empty_cells W i (he.events i hi))

variable {p}

theorem Built.pad (h : p.Built j a) (hj : laneEnd d m j 1 ≤ a)
    (hab : a ≤ b) : p.Built j b := by
  obtain ⟨X,L,hL,hJ,hprev⟩ := h
  let Y := X.blank a
  have he : X.Keeps Y a := X.blank_keeps a
  have inc (k : L.Key) :
      (L.cell k).space ≤ info g b (liveAccess g j (L.cell k).live (L.cell k).pending) :=
    info.weaken hab (fun _ n h => ⟨n,le_rfl,h⟩)
  let N : Pieces d m j b g :=
    { Key := L.Key
      cell := fun k => { L.cell k with retained := inc k _ (L.cell k).retained
                                       potential := (L.cell k).potential.mono (inc k) le_rfl }
      separate := L.separate
      covers := L.covers }
  refine ⟨Y,N,?_,?_,?_⟩
  · rw [he.same_play W T U hj]
    exact hL
  · intro k l hl
    by_cases hlt : l < a
    · rw [he.events l hlt]
      exact inc k _ (hJ k l hlt)
    · rw [blank_event (Keeps.refl Y b) (le_of_not_gt hlt) hl,inter_empty]
      exact @MeasurableSet.empty _ (N.cell k).space
  · intro Z hZ
    obtain ⟨hh,hk⟩ := hprev Z (he.chain hZ hab)
    refine ⟨fun i hi => ?_,hk⟩
    by_cases hia : i < a
    · exact hh _ hia
    · exact Or.inl (Z.J.empty_cells W i (blank_event hZ (le_of_not_gt hia) hi))

end Parameters
end Anderson.Scheduling.Schedule.Replay
