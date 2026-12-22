module

public import General.ConcreteLayoutStages
public import General.ConcreteProgramAnchors
public import General.Addresses
public import General.Reserve

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The physical cubes, trial order and journal use one address per
ordinary tile. The first ordinary sweep and the preliminary sweep occupy
different anchors inside each tile, even for an adaptive active set. -/

noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open AndersonAC AndersonAC.S78 Scales Split

variable {d m j : ℕ} {g H : ℝ} {S : Finset (Torus d m)}
variable (U : Anchors d m g)

/-- An ordinary address is always located in its actual physical tile. -/
theorem ordinary_mem (j : ℕ) (x : Torus d m) :
    ordinaryAnchor U j x ∈ startBox m (gridCoupling j) (home (gridCoupling j) x).val := by
  rw [ordinaryAnchor]
  split
  · rename_i hj
    have hh := U.inside (home g x) true
    simp only [startBox,home,gridDepth,hj]
    exact hh
  · exact (block_nonempty _).choose_spec

theorem ordinary_home (j : ℕ) (x : Torus d m) :
    home (gridCoupling j) (ordinaryAnchor U j x) = home (gridCoupling j) x :=
  home_of_mem (ordinary_mem U j x)

theorem ordinary_eq_iff (j : ℕ) (x y : Torus d m) :
    ordinaryAnchor U j x = ordinaryAnchor U j y ↔
      home (gridCoupling j) x = home (gridCoupling j) y := by
  constructor
  · intro h
    rw [← ordinary_home U j x,← ordinary_home U j y,h]
  · intro h
    unfold ordinaryAnchor
    split
    · rename_i hj
      have hh := congrArg Subtype.val h
      simp only [home,gridDepth,hj] at hh
      have he : home g x = home g y := Subtype.ext hh
      rw [he]
    · exact congrArg (fun b : Block d m (gridCoupling j) => (block_nonempty b).choose) h

namespace StageBoxes
variable (B : StageBoxes d m j g H S)

/-- This definition also assigns an anchor to each empty tile, which
has no trial and can be assigned the empty event. -/
def anchor (i : Fin B.cover.count) : Torus d m :=
  ordinaryAnchor U j (block_nonempty (B.order i)).choose

theorem anchor_home (i : Fin B.cover.count) :
    home (gridCoupling j) (B.anchor U i) = B.order i :=
  (ordinary_home U _ _).trans (home_of_mem (block_nonempty _).choose_spec)

theorem anchor_inj : Function.Injective (B.anchor U) := by
  intro i k h
  apply B.order.injective
  rw [← B.anchor_home U i,← B.anchor_home U k,h]

theorem address_iff (i : Fin B.cover.count) (x : S) :
    x ∈ B.slots i ↔ ordinaryAnchor U j x.val = B.anchor U i := by
  rw [B.slots_iff,anchor,ordinary_eq_iff,home_of_mem (block_nonempty (B.order i)).choose_spec]

theorem ordinary_address (i : Fin B.cover.count) (x : S) (hx : x ∈ B.slots i) :
    atSite (j+1) 0 (ordinaryAnchor U j x.val) = atSite (j+1) 0 (B.anchor U i) :=
  congrArg _ ((B.address_iff U i x).mp hx)

theorem address_inj : Function.Injective (fun i => atSite (j+1) 0 (B.anchor U i)) := by
  intro i k h
  have he := (decode d m).symm.injective h
  exact B.anchor_inj U (Prod.mk.inj he).2

end StageBoxes
end Anderson.Scheduling.Schedule.Replay
