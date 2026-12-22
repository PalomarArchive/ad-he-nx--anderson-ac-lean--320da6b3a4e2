module

public import General.Order
public import General.PreBirth

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A shared countable product of ranks. Each tile uses a distinct
sequence with exactly the required finite cardinalities. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Set Split OAI.Anderson

def slotCode (size block k : ℕ) := Nat.pair size (Nat.pair block k)

def capacity (x : ℕ) : ℕ :=
  (Nat.unpair x).1 - (Nat.unpair (Nat.unpair x).2).2 - 1

theorem slotCode_eq {s t a b k l : ℕ} :
    slotCode s a k = slotCode t b l ↔ s = t ∧ a = b ∧ k = l := by
  simp only [slotCode,Nat.pair_eq_pair]

theorem capacity_eq {s a k : ℕ} (h : k < s) : capacity (slotCode s a k) + 1 = s-k := by
  simp only [capacity,slotCode,Nat.unpair_pair]
  omega

def block {I : Type} (V : Finset I) (j : ℕ) : Order capacity I where
  sites := V
  index := slotCode V.card j
  injective := fun _ _ h => (slotCode_eq.mp h).2.2
  length := fun _ hk => capacity_eq hk

theorem different_blocks {I : Type} (V U : Finset I) {j l : ℕ} (h : j ≠ l) (k r : ℕ) :
    (block V j).index k ≠ (block U l).index r :=
  fun he => h (slotCode_eq.mp he).2.1

variable {d m : ℕ} {g : ℝ}

def tileSet (d m : ℕ) (g : ℝ) : Finset (Label d) :=
  Finset.univ.image (label (4^(6*startDepth g)) : Torus d m → Label d)

abbrev Block (d m : ℕ) (g : ℝ) := ↥(tileSet d m g)

def number (j : Block d m g) : ℕ := (Fintype.equivFin (Block d m g) j).val

theorem number_inj : Function.Injective (number (d := d) (m := m) (g := g)) := by
  intro i j h
  exact (Fintype.equivFin _).injective (Fin.ext h)

theorem block_nonempty (j : Block d m g) : (startBox m g j.val).Nonempty := by
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp j.property
  exact ⟨x,mem_tile.mpr hx⟩

abbrev SiteNum (d m : ℕ) := Fin (Fintype.card (Torus d m))

def location (d m : ℕ) : SiteNum d m ≃ Torus d m := (Fintype.equivFin (Torus d m)).symm

def tileOrder (j : Block d m g) : Order capacity (SiteNum d m) :=
  block ((startBox m g j.val).image (location d m).symm) (number j)

theorem tileOrder_size (j : Block d m g) (hm : startDepth g ≤ m) :
    (tileOrder j).sites.card = (4^(6*startDepth g))^d := by
  change ((startBox m g j.val).image (location d m).symm).card = _
  rw [Finset.card_image_of_injective _ (location d m).symm.injective]
  have hl : sideLength m = 4^(6*startDepth g) * 4^(20*m-6*startDepth g) := by
    rw [sideLength,← pow_add,Nat.add_sub_of_le (by omega : 6*startDepth g ≤ 20*m)]
  exact tile_size_of_mem hl (by positivity) (block_nonempty j)

theorem location_in_block (j : Block d m g) (i : SiteNum d m) (hi : i ∈ (tileOrder j).sites) :
    location d m i ∈ startBox m g j.val := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  rwa [Equiv.apply_symm_apply]

theorem distinct_ranks {j l : Block d m g} (h : j ≠ l) (k r : ℕ) :
    (tileOrder j).index k ≠ (tileOrder l).index r :=
  different_blocks _ _ (number_inj.ne h) k r

end Anderson.Scheduling
