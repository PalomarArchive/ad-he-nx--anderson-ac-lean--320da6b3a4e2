module

public import General.Provisional
public import General.Ledger

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The retained history is not changed by rollback. In the committed
order a rejected block has no pivots and contributes zero to all four
ambient records. A successful block has the same order as its trial. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45
open scoped Classical Matrix.Norms.L2Operator

variable {d m : ℕ} {g C : ℝ} (T : ∀ a : Block d m g, PreScore a C)
variable (j : Block d m g) (ω : Sample d m)

def actual := logOrder ω (numerics T ω)

theorem committed_order (ha : ω ∉ (T j).rejected) :
    trialOrder T j ω = actual T ω := by
  have hn := ((accepts T ω j).mpr ha).1
  have he : provisional T j ω = numerics T ω := by
    funext a
    apply propext
    exact ⟨fun h => h.elim (fun h => h.symm ▸ hn) id,Or.inr⟩
  rw [trialOrder,he,actual]

theorem slot_home (hm : startDepth g ≤ m) {k : ℕ} (hk : k < width d g) :
    home g (visit d m g ω.1 (offset j k)) = j := by
  rw [visit_home hm,offset,Nat.add_mul_div_left _ _ (width_pos _ _),Nat.div_eq_of_lt hk,
    zero_add,blockAt_number]

theorem rejected_skip (hm : startDepth g ≤ m) (hr : ω ∈ (T j).rejected)
    {k : ℕ} (hk : k < width d g) : actual T ω (offset j k) = none := by
  have h : ¬committed ω (numerics T ω) (visit d m g ω.1 (offset j k)) := by
    rw [committed,slot_home j ω hm hk,accepts]
    exact fun h => h.1 hr
  rw [actual,logOrder,if_neg h]

theorem no_contribution (D : Data (Torus d m)) (hm : startDepth g ≤ m)
    (hr : ω ∈ (T j).rejected) {k : ℕ} (hk : k ≤ width d g) :
    kept (actual T ω) (offset j k) = kept (actual T ω) (offset j 0) ∧
    D.ledger (actual T ω) (offset j k) = D.ledger (actual T ω) (offset j 0) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have h := rejected_skip T j ω hm hr (k := k) hk
    have he : offset j (k+1) = offset j k + 1 := by unfold offset; omega
    rw [he,D.same_ledger _ h,Sweep.kept,h]
    exact ih (by omega)

theorem ordered_slot (hm : startDepth g ≤ m) (ha : ω ∉ (T j).rejected)
    {k : ℕ} (hk : k < width d g) :
    let x := location d m ((tileOrder j).nextSite k ω.1)
    actual T ω (offset j k) = if ω.2 x ∈ tagged (rarity d) then some x else none := by
  have he := slot_home j ω hm hk
  have hh := (accepts T ω j).mpr ha
  simp only [actual,logOrder,committed,he,hh,true_and,visit_offset j ω.1 hk]
  all_goals
    rw [visit_offset j ω.1 hk] at he
    simp [he,hh]

theorem slot_indices {l : ℕ} (hl : l < visitCount d m g) :
    ∃ (j : Block d m g) (k : ℕ), k < width d g ∧ offset j k = l := by
  have hq : l / width d g < Fintype.card (Block d m g) :=
    (Nat.div_lt_iff_lt_mul (width_pos _ _)).mpr hl
  refine ⟨blockAt d m g (l / width d g),l % width d g,Nat.mod_lt _ (width_pos _ _),?_⟩
  rw [offset,number_at hq,Nat.mod_add_div]

end Anderson.Scheduling
