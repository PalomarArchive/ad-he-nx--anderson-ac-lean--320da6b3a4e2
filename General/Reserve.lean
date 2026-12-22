module

public import General.RetrySign
public import General.BlockPast

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Disjoint tape cells for the tile permutations, all subsequent
ordering jobs, and all auxiliary signs, including jobs of size two. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set OAI.Anderson

variable {d m : ℕ} {g : ℝ} {I : Type}

def laterNumber (d m : ℕ) (g : ℝ) (k : ℕ) :=
  2 * (Fintype.card (Block d m g) + k) + 1

def later (d m : ℕ) (g : ℝ) (k : ℕ) (s : Finset I) : Order capacity I :=
  block s (laterNumber d m g k)

theorem later_distinct {H : Type} {k l : ℕ} (h : k ≠ l) (s : Finset I) (t : Finset H)
    (a b : ℕ) :
    (later d m g k s).index a ≠ (later d m g l t).index b := by
  intro hEq
  have he : laterNumber d m g k = laterNumber d m g l := (slotCode_eq.mp hEq).2.1
  unfold laterNumber at he
  omega

theorem later_not_coin (k : ℕ) (s : Finset I) (a b : ℕ) :
    (later d m g k s).index a ≠ coin b := by
  intro h
  have he : laterNumber d m g k = 2*b := (slotCode_eq.mp h).2.1
  unfold laterNumber at he
  omega

theorem later_not_early (k : ℕ) (s : Finset I) (j : Block d m g) (a b : ℕ) :
    (later d m g k s).index a ≠ (tileOrder j).index b := by
  intro heq
  have he : laterNumber d m g k = number j := (slotCode_eq.mp heq).2.1
  have h : number j < Fintype.card (Block d m g) := (Fintype.equivFin _ j).isLt
  unfold laterNumber at he
  omega

theorem early_not_coin (hd : 1 ≤ d) (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m)
    (j : Block d m g) (a b : ℕ) : (tileOrder j).index a ≠ coin b := by
  intro h
  have he : (tileOrder j).sites.card = 2 := (slotCode_eq.mp h).1
  rw [tileOrder_size j hm,← pow_mul] at he
  have hh : 4^1 ≤ (4:ℕ)^(6 * startDepth g * d) :=
    Nat.pow_le_pow_right (by norm_num) (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  omega

theorem untouched_exchange {n k : ℕ} {A : Set (Sample d m)}
    (h : MeasurableSet[blocks d m g n] A)
    (hk : ∀ j : Block d m g, ∀ b, (tileOrder j).index b ≠ k)
    (u v : Fin (capacity k+1)) :
    exchange k u v ⁻¹' A = A := by
  ext ω
  refine h.2 (exchange k u v ω) ω ⟨?_,fun _ _ => ⟨rfl,rfl⟩⟩
  intro j hj b
  simp [exchange,transposeRank,permutations,hk j b]

theorem unused_sign (hd : 1 ≤ d) (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m)
    {n : ℕ} {A : Set (Sample d m)} (h : MeasurableSet[blocks d m g n] A) (b : ℕ) :
    flip b ⁻¹' A = A :=
  untouched_exchange h (fun j a => early_not_coin hd hn hm j a b) _ _

theorem unused_order {n : ℕ} {A : Set (Sample d m)}
    (h : MeasurableSet[blocks d m g n] A) (k : ℕ) (s : Finset I) (a : ℕ)
    (u v : Fin (capacity ((later d m g k s).index a)+1)) :
    exchange ((later d m g k s).index a) u v ⁻¹' A = A :=
  untouched_exchange h (fun j b => (later_not_early k s j a b).symm) _ _

end Anderson.Scheduling
