module

public import General.FirstState
public import General.MarkTrace

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Addressing a physical prefix of one tile. A prefix consists of the
committed deletions of previous tiles and the tagged slots already
visited in the tentative tile. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson

variable {d m : ℕ} {g : ℝ} (j : Block d m g)

def offset (k : ℕ) := k + width d g * number j

theorem end_le (k : ℕ) (hk : k ≤ width d g) : offset j k ≤ visitCount d m g := by
  have hn : number j + 1 ≤ Fintype.card (Block d m g) := (Fintype.equivFin _ j).isLt
  have h := Nat.mul_le_mul_left (width d g) hn
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (width d g) (Fintype.card _)] at h
  unfold offset visitCount
  omega

theorem offset_lt {i : Block d m g} (hi : number i < number j) {r : ℕ} (hr : r < width d g)
    (k : ℕ) : offset i r < offset j k := by
  have h := Nat.mul_le_mul_left (width d g) (show number i + 1 ≤ number j from hi)
  rw [Nat.mul_add,Nat.mul_one] at h
  unfold offset
  omega

theorem offset_strict {k : ℕ} (hk : k < width d g) : offset j k < visitCount d m g := by
  have h := end_le j (k+1) hk
  unfold offset at *
  omega

theorem visit_offset (z : Tape capacity) {k : ℕ} (hk : k < width d g) :
    visit d m g z (offset j k) = location d m ((tileOrder j).nextSite k z) := by
  have hq : offset j k / width d g = number j := by
    rw [offset,Nat.add_mul_div_left _ _ (width_pos _ _),Nat.div_eq_of_lt hk,zero_add]
  rw [visit,hq,blockAt_number]
  simp only [offset,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]

theorem remains_at (z : Tape capacity) (i : SiteNum d m) {r : ℕ}
    (hr : r < (tileOrder j).sites.card) (he : (tileOrder j).nextSite r z = i) (k : ℕ) :
    i ∉ (tileOrder j).rem k z ↔ r < k := by
  constructor
  · intro hn
    by_contra! h
    exact hn ((tileOrder j).anti z h (he ▸ (tileOrder j).mem r hr z))
  · intro h hi
    have hh := (tileOrder j).anti z (show r+1 ≤ k from h) hi
    change i ∈ (tileOrder j).rem (r+1) z at hh
    rw [Order.succ,he] at hh
    exact Finset.notMem_erase _ _ hh

theorem arrived (hm : startDepth g ≤ m) (z : Tape capacity)
    (k : ℕ) (hk : k ≤ width d g) (x : Torus d m) :
    (∃ l < offset j k, visit d m g z l = x) ↔
      number (home g x) < number j ∨
        (home g x = j ∧ (location d m).symm x ∉ (tileOrder j).rem k z) := by
  let i := home g x
  have hx : (location d m).symm x ∈ (tileOrder i).sites :=
    Finset.mem_image_of_mem _ (show x ∈ startBox m g i.val from mem_tile.mpr rfl)
  obtain ⟨r,hr,he⟩ := (tileOrder i).reached z hx
  have hr' : r < width d g := by rw [tileOrder_size i hm] at hr; exact hr
  have he' : visit d m g z (offset i r) = x := by
    rw [visit_offset _ _ hr',he,Equiv.apply_symm_apply]
  have hiff : (∃ l < offset j k, visit d m g z l = x) ↔ offset i r < offset j k := by
    constructor
    · rintro ⟨l,hl,heq⟩
      rwa [← visit_inj hm z (hl.trans_le (end_le j k hk)) (offset_strict i hr')
        (heq.trans he'.symm)]
    · exact fun h => ⟨_,h,he'⟩
  rw [hiff]
  change offset i r < offset j k ↔ number i < number j ∨ (i = j ∧ _)
  rcases lt_trichotomy (number i) (number j) with h|h|h
  · exact iff_of_true (offset_lt j h hr' k) (Or.inl h)
  · have hh := number_inj h
    rw [← hh,remains_at i z _ hr he]
    simp [offset]
  · have heq : i ≠ j := fun e => h.ne (congrArg number e.symm)
    have hn : ¬offset i r < offset j k := by
      by_cases hl : k < width d g
      · exact not_lt.mpr (offset_lt i h hl r).le
      · have hb := Nat.mul_le_mul_left (width d g) (show number j+1 ≤ number i from h)
        rw [Nat.mul_add,Nat.mul_one] at hb
        unfold offset
        omega
    simp [heq,hn,not_lt.mpr h.le]

end Anderson.Scheduling
