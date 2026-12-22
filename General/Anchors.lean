module

public import General.BlockDistance
public import General.MarkTrace
public import General.FirstState

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial and ordinary failures can both occur in the same tile at
the first recorded scale. Assign two different representatives inside
that tile, keeping the clearing labels in their own birth class. -/
noncomputable section
namespace Anderson.Scheduling
open Split History AndersonAC.S78

variable {d m : ℕ} {g : ℝ}

structure Anchors (d m : ℕ) (g : ℝ) where
  pick : Block d m g → Bool → Torus d m
  inside : ∀ j b, pick j b ∈ startBox m g j.val
  separate : ∀ j, pick j false ≠ pick j true

theorem anchors_exist (hd : 1 ≤ d) (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m) :
    Nonempty (Anchors d m g) := by
  have hh (j : Block d m g) : ∃ a b, a ∈ startBox m g j.val ∧ b ∈ startBox m g j.val ∧ a ≠ b := by
    apply Finset.one_lt_card_iff.mp
    have hc := tileOrder_size j hm
    change ((startBox m g j.val).image (location d m).symm).card = _ at hc
    rw [Finset.card_image_of_injective _ (location d m).symm.injective] at hc
    rw [hc,← pow_mul]
    exact Nat.one_lt_pow (by positivity) (by norm_num)
  choose a b ha hb hn' using hh
  exact ⟨⟨fun j t => if t then b j else a j, fun j t => by
    cases t
    · exact ha j
    · exact hb j,hn'⟩⟩

namespace Anchors
variable (U : Anchors d m g)

def label (j : Block d m g) (b : Bool) : BirthLabel (Torus d m) :=
  ⟨startDepth g+1,.tile,U.pick j b⟩

theorem label_inj {i j : Block d m g} {a b : Bool} (he : U.label i a = U.label j b) :
    i = j ∧ a = b := by
  have hh : U.pick i a = U.pick j b := congrArg BirthLabel.anchor he
  have hi := home_of_mem (U.inside i a)
  rw [hh,home_of_mem (U.inside j b)] at hi
  subst j
  refine ⟨rfl,?_⟩
  cases a <;> cases b
  · rfl
  · exact False.elim (U.separate _ hh)
  · exact False.elim (U.separate _ hh.symm)
  · rfl

theorem nearby (hd : 1 ≤ d) (hm : 0 < m) {C : ℝ} (hc : (d:ℝ) ≤ C)
    (x : Torus d m) (b : Bool) :
    physicalDistance d m x (U.label (home g x) b).anchor ≤
      C * (4:ℝ)^((8 + nu d) * ((startDepth g+1:ℕ):ℝ)) := by
  have hx : x ∈ startBox m g (home g x).val := mem_tile.mpr rfl
  refine (block_diameter hm hx (U.inside _ b)).trans ?_
  have hC : 0 ≤ C := (Nat.cast_nonneg _).trans hc
  apply mul_le_mul hc _ (by positivity) hC
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hu := (nu_range hd).1
  nlinarith [Nat.cast_nonneg (α := ℝ) (startDepth g)]

theorem born {H C : ℝ} (hd : 1 ≤ d) (hm : 0 < m) (hc : (d:ℝ) ≤ C)
    (T : ∀ j : Block d m g, PreScore j H) (B : BirthLabel (Torus d m) → Set (Sample d m))
    (hB : ∀ j, (T j).rejected ⊆ B (U.label j false))
    {ω : Sample d m} {x : Torus d m} (hp : x ∈ (firstState T ω).pending) :
    freshMark C B (startDepth g+1) x ω :=
  ⟨U.label (home g x) false,rfl,hB _ ((pending_iff T ω x).mp hp),U.nearby hd hm hc x false⟩

end Anchors
end Anderson.Scheduling
