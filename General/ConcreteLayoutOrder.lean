module

public import General.SweepChain
public import Mathlib.Data.Finset.Sort

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scheduling finite tile permutations in the journal's address order.
An empty tile uses only idle slots. A nonempty tile consumes a contiguous
list of exactly its own length followed by idle slots. This keeps the
global order independent of the number of earlier inactive sites. -/
noncomputable section
namespace Anderson.Scheduling
open Sweep

variable {I : Type} [Fintype I] {n : ℕ}

theorem address_order (f : Fin n → ℕ) (hin : Function.Injective f) :
    ∃ rank : Fin n ≃ Fin n, ∀ i j, rank i < rank j ↔ f i < f j := by
  let e := Equiv.ofInjective f hin
  let _ : Fintype (Set.range f) := Fintype.ofEquiv (Fin n) e
  let a := Fintype.orderIsoFinOfCardEq (Set.range f)
    ((Fintype.card_congr e.symm).trans (Fintype.card_fin _))
  refine ⟨e.trans a.symm.toEquiv,fun i j => ?_⟩
  exact a.symm.lt_iff_lt

structure TileList (sites : Fin n → Finset I) where
  rank : Fin n ≃ Fin n
  next : ∀ i, Fin (sites i).card → I
  partition : ∀ x : I, ∃! i, x ∈ sites i
  mem : ∀ i k, next i k ∈ sites i
  injective : ∀ i, Function.Injective (next i)
  onto : ∀ i, ∀ x ∈ sites i, ∃ k, next i k = x

namespace TileList
variable {sites : Fin n → Finset I} (L : TileList sites)

def span (I : Type) [Fintype I] := Fintype.card I + 1

theorem span_pos (I : Type) [Fintype I] : 0 < span I := Nat.succ_pos _

def length (_L : TileList sites) := n * span I

def time (i : Fin n) (k : ℕ) := k + span I * (L.rank i).val

theorem length_iff (l : ℕ) : l < L.length ↔ l / span I < n :=
  (Nat.div_lt_iff_lt_mul (span_pos I)).symm

def tile (l : ℕ) (hl : l < L.length) : Fin n :=
  L.rank.symm ⟨l / span I, (L.length_iff l).mp hl⟩

theorem rank_tile (l : ℕ) (hl : l < L.length) :
    (L.rank (L.tile l hl)).val = l / span I := by
  rw [tile,Equiv.apply_symm_apply]

theorem time_quot (i : Fin n) {k : ℕ} (hk : k < span I) :
    L.time i k / span I = (L.rank i).val := by
  rw [time,Nat.add_mul_div_left _ _ (span_pos I),Nat.div_eq_of_lt hk,zero_add]

theorem time_lt (i : Fin n) {k : ℕ} (hk : k < span I) : L.time i k < L.length := by
  rw [L.length_iff,L.time_quot i hk]
  exact (L.rank i).isLt

theorem time_earlier {i j : Fin n} (h : L.rank i < L.rank j) {k : ℕ} (hk : k < span I)
    (l : ℕ) : L.time i k < L.time j l := by
  have hh := Nat.mul_le_mul_left (span I) (show (L.rank i).val+1 ≤ (L.rank j).val from h)
  rw [Nat.mul_add,Nat.mul_one] at hh
  unfold time
  omega

theorem tile_time (i : Fin n) {k : ℕ} (hk : k < span I) :
    L.tile (L.time i k) (L.time_lt i hk) = i := by
  apply L.rank.injective
  exact Fin.ext ((L.rank_tile _ _).trans (L.time_quot i hk))

def draw (i : Fin n) (k : ℕ) : Option I :=
  if h : k < (sites i).card then some (L.next i ⟨k,h⟩) else none

def sequence (l : ℕ) : Option I :=
  if hl : l < L.length then
    L.draw (L.tile l hl) (l % span I)
  else none

theorem active (l : ℕ) (hl : l < L.length) (x : I) (he : L.sequence l = some x) :
    ∃ k : Fin (sites (L.tile l hl)).card, l % span I = k.val ∧ L.next (L.tile l hl) k = x := by
  rw [sequence,dite_eq_left hl,draw] at he
  split at he
  · rename_i h
    exact ⟨⟨_,h⟩,rfl,Option.some.inj he⟩
  · contradiction

theorem reached (x : I) : ∃ l < L.length, L.sequence l = some x := by
  obtain ⟨i,hi,_⟩ := L.partition x
  obtain ⟨k,rfl⟩ := L.onto i x hi
  have hk : k.val < span I := k.isLt.trans_le ((Finset.card_le_univ _).trans (Nat.le_succ _))
  have hr : L.time i k.val % span I = k.val := by
    rw [time,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  refine ⟨_,L.time_lt i hk,?_⟩
  rw [sequence,dite_eq_left (L.time_lt i hk),L.tile_time i hk,hr,draw,dite_eq_left k.isLt]

theorem exhausted [DecidableEq I] : kept L.sequence L.length = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨l,hl,he⟩ := L.reached x
  exact (mem_kept L.sequence x _).mp hx _ hl he

theorem fresh : FreshOrder L.sequence L.length := by
  intro l hl x he k hk he'
  have hk' := hk.trans hl
  obtain ⟨i,h₁,e₁⟩ := L.active l hl x he
  obtain ⟨j,h₂,e₂⟩ := L.active k hk' x he'
  have h₃ : x ∈ sites (L.tile l hl) := e₁ ▸ L.mem _ i
  have h₄ : x ∈ sites (L.tile k hk') := e₂ ▸ L.mem _ j
  have htile := (L.partition x).unique h₃ h₄
  have hq : l / span I = k / span I := by
    rw [← L.rank_tile l hl,← L.rank_tile k hk',htile]
  have hr : l % span I = k % span I := by
    revert i j
    generalize L.tile l hl = a at htile ⊢
    generalize L.tile k hk' = b at htile ⊢
    subst b
    intro i h₁ e₁ j h₂ e₂
    exact h₁.trans ((congrArg Fin.val (L.injective _ (e₁.trans e₂.symm))).trans h₂.symm)
  have heq := Nat.mod_add_div l (span I)
  rw [hr,hq,Nat.mod_add_div] at heq
  exact hk.ne heq

/-- Prefix partition retained for the per-tile estimates. -/
def times (k : ℕ) (i : Fin n) : Finset ℕ :=
  (Finset.range k).filter fun l => l / span I = (L.rank i).val

theorem unique {k l : ℕ} (hk : k ≤ L.length) (hl : l < k) : ∃! i, l ∈ L.times k i := by
  refine ⟨L.tile l (hl.trans_le hk),Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hl,(L.rank_tile _ _).symm⟩,fun i hi => ?_⟩
  exact L.rank.injective (Fin.ext (((Finset.mem_filter.mp hi).2).symm.trans (L.rank_tile _ _).symm))

theorem prefix_sub (k : ℕ) (i : Fin n) : L.times k i ⊆ Finset.range k :=
  Finset.filter_subset _ _

theorem site {k l : ℕ} (hk : k ≤ L.length) {x : I} (he : L.sequence l = some x)
    {i : Fin n} (hi : l ∈ L.times k i) : x ∈ sites i := by
  obtain ⟨hl,hh⟩ := Finset.mem_filter.mp hi
  have hlt : l < L.length := (Finset.mem_range.mp hl).trans_le hk
  obtain ⟨a,_,ha⟩ := L.active l hlt x he
  have ht := L.rank.injective (Fin.ext ((L.rank_tile l hlt).trans hh))
  exact ht ▸ (show x ∈ sites (L.tile l hlt) from ha ▸ L.mem _ a)


def cutoff (k : ℕ) (i : Fin n) : ℕ := min (sites i).card (k - span I * (L.rank i).val)

theorem cutoff_le (k : ℕ) (i : Fin n) : L.cutoff k i ≤ (sites i).card := min_le_left _ _

theorem time_sequence (i : Fin n) (k : Fin (sites i).card) :
    L.sequence (L.time i k.val) = some (L.next i k) := by
  have hk : k.val < span I := k.isLt.trans_le ((Finset.card_le_univ _).trans (Nat.le_succ _))
  have hr : L.time i k.val % span I = k.val := by
    rw [time,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  rw [sequence,dite_eq_left (L.time_lt i hk),L.tile_time i hk,hr,draw,dite_eq_left k.isLt]

theorem sum_times {E : Type} [AddCommMonoid E] {k : ℕ} (hk : k ≤ L.length) (i : Fin n)
    (f : ℕ → E) (hz : ∀ l, L.sequence l = none → f l = 0) :
    ∑ l ∈ L.times k i, f l = ∑ r ∈ Finset.range (L.cutoff k i), f (L.time i r) := by
  have hs : (Finset.range (L.cutoff k i)).image (L.time i) ⊆ L.times k i := by
    intro l hl
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hl
    have hh := Finset.mem_range.mp hr
    have hspan : r < span I :=
      (hh.trans_le (L.cutoff_le _ _)).trans_le ((Finset.card_le_univ _).trans (Nat.le_succ _))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,L.time_quot _ hspan⟩
    unfold cutoff at hh
    unfold time
    omega
  rw [← Finset.sum_subset hs (f := f) ?_]
  · exact Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)
  intro l hl hn
  obtain ⟨hl,hh⟩ := Finset.mem_filter.mp hl
  have hlk := Finset.mem_range.mp hl
  have hlt : l < L.length := hlk.trans_le hk
  apply hz
  have ht := L.rank.injective (Fin.ext ((L.rank_tile l hlt).trans hh))
  have he : L.time i (l % span I) = l := by
    rw [time,← hh,Nat.mod_add_div]
  have h₀ : ¬ l % span I < (sites i).card := by
    intro hu
    apply hn
    refine Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr ?_,he⟩
    unfold time at he
    unfold cutoff
    omega
  rw [sequence,dite_eq_left hlt,ht,draw,dite_eq_right h₀]

end TileList
end Anderson.Scheduling
