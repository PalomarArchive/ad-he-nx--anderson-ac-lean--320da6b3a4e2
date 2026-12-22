module

public import General.ConcreteProgramPhysical
public import General.ConcreteComparisonAdapted
public import General.ConcreteProgram
public import General.Observable

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Countable partitions at the boundary between two lanes. The live and
pending sets are constant on each piece. Numerical potentials have
representatives using the available information. Earlier flags remain
observable on that piece, including the ones that caused rollbacks.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set Function AndersonAC.S78
open scoped Classical

variable {P : Law} {d m j a b : ℕ} {g H : ℝ} {S A : Sites d m}

def laneStart (d m s : ℕ) (u : Fin 3) := (s*3+u.val)*Fintype.card (Torus d m)
def laneEnd (d m s : ℕ) (u : Fin 3) := (s*3+u.val+1)*Fintype.card (Torus d m)

theorem lane_bounds (s : ℕ) (u : Fin 3) (x : Torus d m) :
    laneStart d m s u ≤ atSite s u x ∧ atSite s u x < laneEnd d m s u := by
  rw [atSite_eq,laneStart,laneEnd,Nat.add_mul (s*3+u.val) 1,one_mul]
  have := (Fintype.equivFin _ x).isLt
  omega

theorem in_lane {s i : ℕ} {u : Fin 3} :
    laneStart d m s u ≤ i ∧ i < laneEnd d m s u ↔ (decode d m i).1 = (s,u) := by
  let x := (decode d m i).2
  generalize he : (decode d m i).1 = y
  obtain ⟨r,k⟩ := y
  have hh : atSite r k x = i := by
    rw [atSite,← he]
    exact (decode d m).symm_apply_apply _
  have hb := lane_bounds r k x
  rw [hh] at hb
  have h₀ : 0 < Fintype.card (Torus d m) := Fintype.card_pos
  constructor
  · intro hn
    have hu : s*3+u.val < r*3+k.val+1 :=
      (Nat.mul_lt_mul_right h₀).mp (hn.1.trans_lt hb.2)
    have hv : r*3+k.val < s*3+u.val+1 :=
      (Nat.mul_lt_mul_right h₀).mp (hb.1.trans_lt hn.2)
    exact Prod.ext (by dsimp;omega) (by dsimp;ext;omega)
  · rintro heq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact hb

structure Piece (d m j a : ℕ) (g : ℝ) where
  live : Sites d m
  pending : Sites d m
  V : Sample d m → Torus d m → ℝ
  domain : Set (Sample d m)
  inhabited : Nonempty ↥live
  retained : MeasurableSet[info g a (liveAccess g j live pending)] domain
  potential : Measurable[info g a (liveAccess g j live pending)] V

namespace Piece
variable (p : Piece d m j a g)

abbrev space := info g a (liveAccess g j p.live p.pending)
def state (ω : Sample d m) : Potential (Torus d m) := ⟨p.live,p.pending,p.V ω⟩
theorem known : MeasurableSet p.domain := info.ambient _ p.retained

def remembers (J : Journal d m) : Prop :=
  ∀ l < a, MeasurableSet[p.space] (p.domain ∩ J.event (decode d m l))
end Piece

structure Pieces (d m j a : ℕ) (g : ℝ) where
  Key : Type
  [countable : Countable Key]
  cell : Key → Piece d m j a g
  separate : Pairwise (Disjoint on (fun k => (cell k).domain))
  covers : ∀ ω, ∃ k, ω ∈ (cell k).domain

attribute [instance] Pieces.countable

namespace Pieces
variable (L : Pieces d m j a g)

def describes (f : Sample d m → Potential (Torus d m)) : Prop :=
  ∀ k, ∀ ω ∈ (L.cell k).domain, f ω = (L.cell k).state ω

def remembers (J : Journal d m) : Prop := ∀ k, (L.cell k).remembers J

def key (ω : Sample d m) := (L.covers ω).choose

theorem mem (ω : Sample d m) : ω ∈ (L.cell (L.key ω)).domain := (L.covers ω).choose_spec

theorem key_eq {ω : Sample d m} {k : L.Key} (h : ω ∈ (L.cell k).domain) : L.key ω = k :=
  Classical.byContradiction fun hn => Set.disjoint_left.mp (L.separate hn) (L.mem ω) h

theorem key_meas (k : L.Key) : MeasurableSet {ω | L.key ω = k} := by
  have he : {ω | L.key ω = k} = (L.cell k).domain := by
    ext ω
    exact ⟨fun h => (show L.key ω = k from h) ▸ L.mem ω,L.key_eq⟩
  rw [he]
  exact (L.cell k).known

end Pieces

variable (W : Split P (rarity d)) (T : ∀ i : Block d m g, PreScore i H)
variable (U : Anchors d m g) (J : Journal d m) (R : Record d m)

theorem nonempty_state (hd : 2 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hk : d ≤ startDepth g)
    (hm : 4 * startDepth g ≤ m) (hj : startDepth g ≤ j) (hj' : j ≤ m) (ω : Sample d m) :
    Nonempty ↥(states W T U J R j ω).live := by
  have hsub (n) (hn : j ≤ n) :
      (states W T U J R n ω).live ⊆ (states W T U J R j ω).live := by
    induction n,hn using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ k h ih =>
      rw [states_next W T U J R (hj.trans h),live_next]
      exact Finset.Subset.trans Finset.sdiff_subset ih
  have hcard := live_half W T U J R hd hg hs hk hm ω
  have he := Finset.card_le_card (hsub m hj')
  have hp := Fintype.card_pos (α := Torus d m)
  exact (Finset.card_pos.mp (by omega : 0 < (states W T U J R j ω).live.card)).to_subtype

end Anderson.Scheduling.Schedule.Replay
