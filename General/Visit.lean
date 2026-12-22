module

public import General.BlockOrder
public import General.TagOrder

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Concatenation of the separately shuffled nonempty tiles. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Set Split OAI.Anderson

variable {b : ℕ → ℕ} {I : Type} [DecidableEq I] [Fintype I] [Nonempty I]

theorem Order.different (O : Order b I) (z : Tape b) {k l : ℕ}
    (hk : k < O.sites.card) (hl : l < O.sites.card) (he : O.nextSite k z = O.nextSite l z) :
    k = l := by
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (O.no_repeat h hl z he.symm)
  · exact h
  · exact False.elim (O.no_repeat h hk z he)

theorem Order.reached (O : Order b I) (z : Tape b) {i : I} (hi : i ∈ O.sites) :
    ∃ k < O.sites.card, O.nextSite k z = i := by
  by_contra h
  have hh (k : ℕ) (hk : k ≤ O.sites.card) : i ∈ O.rem k z := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [O.succ,Finset.mem_erase]
      exact ⟨fun he => h ⟨k,hk,he.symm⟩,ih (by omega)⟩
  have he := hh _ le_rfl
  rw [O.exhausted] at he
  exact Finset.notMem_empty _ he

variable {d m : ℕ} {g : ℝ}

def home (g : ℝ) (x : Torus d m) : Block d m g :=
  ⟨label (4^(6*startDepth g)) x,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def blockAt (d m : ℕ) (g : ℝ) (n : ℕ) : Block d m g :=
  if h : n < Fintype.card (Block d m g) then (Fintype.equivFin _).symm ⟨n,h⟩
  else home g 0

theorem blockAt_number (j : Block d m g) : blockAt d m g (number j) = j := by
  have h : number j < Fintype.card (Block d m g) := (Fintype.equivFin _ j).isLt
  rw [blockAt,dif_pos h]
  exact (Fintype.equivFin _).symm_apply_apply j

theorem number_at {n : ℕ} (h : n < Fintype.card (Block d m g)) :
    number (blockAt d m g n) = n := by
  rw [blockAt,dif_pos h,number,Equiv.apply_symm_apply]

def width (d : ℕ) (g : ℝ) := (4^(6*startDepth g) : ℕ)^d

theorem width_pos (d : ℕ) (g : ℝ) : 0 < width d g := by unfold width; positivity

def visitCount (d m : ℕ) (g : ℝ) := Fintype.card (Block d m g) * width d g

def visit (d m : ℕ) (g : ℝ) (z : Tape capacity) (k : ℕ) : Torus d m :=
  let j := blockAt d m g (k / width d g)
  location d m ((tileOrder j).nextSite (k % width d g) z)

theorem visit_home (hm : startDepth g ≤ m) (z : Tape capacity) (k : ℕ) :
    home g (visit d m g z k) = blockAt d m g (k / width d g) := by
  let j := blockAt d m g (k / width d g)
  have hk : k % width d g < (tileOrder j).sites.card := by
    rw [tileOrder_size j hm]
    exact Nat.mod_lt k (width_pos d g)
  have he := (tileOrder j).anti z (Nat.zero_le (k % width d g)) ((tileOrder j).mem _ hk z)
  exact Subtype.ext (mem_tile.mp (location_in_block j _ he))

theorem visit_inj (hm : startDepth g ≤ m) (z : Tape capacity) {k l : ℕ}
    (hk : k < visitCount d m g) (hl : l < visitCount d m g)
    (he : visit d m g z k = visit d m g z l) : k = l := by
  have hq : blockAt d m g (k / width d g) = blockAt d m g (l / width d g) := by
    rw [← visit_home hm z,← visit_home hm z,he]
  have hw := width_pos d g
  have hr := congrArg number hq
  rw [number_at ((Nat.div_lt_iff_lt_mul hw).mpr hk),
      number_at ((Nat.div_lt_iff_lt_mul hw).mpr hl)] at hr
  simp only [visit,hq,Equiv.apply_eq_iff_eq] at he
  let j := blockAt d m g (l / width d g)
  have hs : (tileOrder j).sites.card = width d g := tileOrder_size j hm
  have hm' := (tileOrder j).different z (k := k % width d g) (l := l % width d g)
    (by rw [hs]; exact Nat.mod_lt _ hw) (by rw [hs]; exact Nat.mod_lt _ hw) he
  have h1 := Nat.mod_add_div k (width d g)
  rw [hm',hr,Nat.mod_add_div] at h1
  exact h1.symm

theorem visit_all (hm : startDepth g ≤ m) (z : Tape capacity) (x : Torus d m) :
    ∃ k < visitCount d m g, visit d m g z k = x := by
  let j := home g x
  have hs : (tileOrder j).sites.card = width d g := tileOrder_size j hm
  have hx : (location d m).symm x ∈ (tileOrder j).sites :=
    Finset.mem_image_of_mem _ (show x ∈ startBox m g j.val from mem_tile.mpr rfl)
  obtain ⟨r,hr,he⟩ := (tileOrder j).reached z hx
  rw [hs] at hr
  have hw := width_pos d g
  have hq : (r + width d g * number j) / width d g = number j := by
    rw [Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hr,zero_add]
  refine ⟨r+width d g*number j,(Nat.div_lt_iff_lt_mul hw).mp ?_,?_⟩
  · rw [hq]
    exact (Fintype.equivFin _ j).isLt
  · simp only [visit,hq,blockAt_number,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
      he,Equiv.apply_symm_apply]

end Anderson.Scheduling
