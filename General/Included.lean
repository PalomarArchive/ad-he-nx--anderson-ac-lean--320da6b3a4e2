module

public import General.Rollback

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Included slot sets at any global prefix. Slots are retained even on
failure, in which case every committed update in the block is zero. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45
open scoped Classical Matrix.Norms.L2Operator

variable {d m : ℕ} {g : ℝ} (j : Block d m g) (n : ℕ)

def lengthAt := min (width d g) (n - width d g * number j)

def addresses : ℕ ↪ ℕ := ⟨offset j, by intro x y he; unfold offset at he; omega⟩

def included := (Finset.range (lengthAt j n)).map (addresses j)

theorem included_iff (l : ℕ) :
    l ∈ included j n ↔ l < n ∧ ∃ k < width d g, offset j k = l := by
  rw [included,Finset.mem_map]
  simp only [Finset.mem_range,lengthAt,lt_min_iff]
  constructor
  · rintro ⟨k,⟨hk,hn⟩,rfl⟩
    exact ⟨by change offset j k < n; unfold offset; omega,k,hk,rfl⟩
  · rintro ⟨hl,k,hk,rfl⟩
    exact ⟨k,⟨hk,by unfold offset at hl; omega⟩,rfl⟩

theorem included_home (hm : startDepth g ≤ m) (ω : Sample d m) {l : ℕ}
    (hl : l ∈ included j n) : home g (visit d m g ω.1 l) = j := by
  obtain ⟨k,hk,rfl⟩ := ((included_iff j n l).mp hl).2
  exact slot_home j ω hm hk

theorem included_unique (hn : n ≤ visitCount d m g) {l : ℕ} (hl : l < n) :
    ∃! j : Block d m g, l ∈ included j n := by
  obtain ⟨i,k,hk,rfl⟩ := slot_indices (hl.trans_le hn)
  refine ⟨i,(included_iff _ _ _).mpr ⟨hl,k,hk,rfl⟩,?_⟩
  intro a ha
  obtain ⟨r,hr,he⟩ := ((included_iff _ _ _).mp ha).2
  apply number_inj
  have hh := congrArg (· / width d g) he
  rw [offset,offset,Nat.add_mul_div_left _ _ (width_pos _ _),
      Nat.add_mul_div_left _ _ (width_pos _ _),Nat.div_eq_of_lt hr,Nat.div_eq_of_lt hk,
      zero_add,zero_add] at hh
  exact hh

theorem included_subset : included j n ⊆ Finset.range n :=
  fun l h => Finset.mem_range.mpr ((included_iff _ _ _).mp h).1

theorem included_site {C : ℝ} (T : ∀ a : Block d m g, PreScore a C) (hm : startDepth g ≤ m)
    (ω : Sample d m) {l : ℕ} (hl : l ∈ included j n) {x : Torus d m}
    (hx : actual T ω l = some x) : x ∈ startBox m g j.val := by
  have he := ((logOrder_iff ω (numerics T ω) l x).mp hx).1
  have hh := included_home j n hm ω hl
  rw [he] at hh
  rw [← hh]
  exact mem_tile.mpr rfl

end Anderson.Scheduling
