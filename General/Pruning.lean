module

public import General.Law

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Dyadic pruning, the first part of Lemma 2. At a finite horizon the
recursion tests the children before testing the parent. Passing to the
intersection keeps the same lower bound on every occupied cell. -/
noncomputable section
namespace Anderson.Pruning
open MeasureTheory Set Filter Topology
open scoped ENNReal

structure Cell where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

namespace Cell
variable (I : Cell)

def region := Ioc I.lo I.hi
def width : ℝ := I.hi - I.lo
def mid : ℝ := (I.lo + I.hi) / 2

theorem pos : 0 < I.width := sub_pos.mpr I.lt

theorem meas : MeasurableSet I.region := measurableSet_Ioc

def left : Cell := ⟨I.lo, I.mid, by unfold mid; linarith [I.lt]⟩
def right : Cell := ⟨I.mid, I.hi, by unfold mid; linarith [I.lt]⟩

theorem split : I.left.region ∪ I.right.region = I.region :=
  Ioc_union_Ioc_eq_Ioc I.left.lt.le I.right.lt.le

theorem disj : Disjoint I.left.region I.right.region := by
  refine disjoint_left.mpr fun x hx hy => ?_
  exact (not_lt.mpr hx.2) hy.1

theorem width_left : I.left.width = I.width / 2 := by
  unfold width left mid
  dsimp
  ring

theorem width_right : I.right.width = I.width / 2 := by
  unfold width right mid
  dsimp
  ring

theorem left_sub : I.left.region ⊆ I.region := by
  conv_rhs => rw [← I.split]
  exact subset_union_left

theorem right_sub : I.right.region ⊆ I.region := by
  conv_rhs => rw [← I.split]
  exact subset_union_right

end Cell

/-- All descendants of a root, indexed by depth. -/
inductive Desc (root : Cell) : ℕ → Cell → Prop
  | here : Desc root 0 root
  | left {j I} : Desc root j I → Desc root (j+1) I.left
  | right {j I} : Desc root j I → Desc root (j+1) I.right

theorem Desc.width {root I : Cell} {j : ℕ} (h : Desc root j I) :
    I.width = root.width / 2 ^ j := by
  induction h with
  | here => simp
  | left _ ih => rw [Cell.width_left, ih, pow_succ, div_div]
  | right _ ih => rw [Cell.width_right, ih, pow_succ, div_div]

variable (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ)

def floorMass (j : ℕ) (I : Cell) : ℝ := a * I.width / ((j : ℝ)+1)^2

def cut (t : ℝ) (s : Set ℝ) : Set ℝ := if t ≤ μ.real s then s else ∅

omit [IsFiniteMeasure μ] in
theorem cut_sub (t : ℝ) (S : Set ℝ) : cut μ t S ⊆ S := by
  unfold cut
  split
  · exact Subset.rfl
  · exact empty_subset _

theorem cut_mono (t : ℝ) {S T : Set ℝ} (h : S ⊆ T) : cut μ t S ⊆ cut μ t T := by
  unfold cut
  split
  next hh =>
    rw [if_pos (hh.trans (measureReal_mono h))]
    exact h
  · exact empty_subset _

theorem cut_kept {t : ℝ} {S : Set ℝ} (hne : (cut μ t S).Nonempty) :
    cut μ t S = S ∧ t ≤ μ.real (cut μ t S) := by
  by_cases h : t ≤ μ.real S
  · rw [cut, if_pos h]
    exact ⟨rfl, h⟩
  · rw [cut, if_neg h] at hne
    exact (not_nonempty_empty hne).elim

omit [IsFiniteMeasure μ] in
theorem cut_cost {t : ℝ} (ht : 0 ≤ t) (s : Set ℝ) :
    μ.real s - μ.real (cut μ t s) ≤ t := by
  unfold cut
  split
  · simpa
  next h => simpa using (not_le.mp h).le

def trim : ℕ → ℕ → Cell → Set ℝ
  | 0, _, I => I.region
  | k+1, j, I => cut μ (floorMass a j I)
      (trim k (j+1) I.left ∪ trim k (j+1) I.right)

omit [IsFiniteMeasure μ] in
theorem trim_meas (k j : ℕ) (I : Cell) : MeasurableSet (trim μ a k j I) := by
  induction k generalizing j I with
  | zero => exact I.meas
  | succ k ih =>
    rw [trim, cut]
    split
    · exact (ih _ _).union (ih _ _)
    · exact MeasurableSet.empty

theorem trim_anti (j : ℕ) (I : Cell) : Antitone (fun k => trim μ a k j I) := by
  apply antitone_nat_of_succ_le
  intro k
  induction k generalizing j I with
  | zero =>
    simp only [trim, Cell.split]
    exact cut_sub _ _ _
  | succ k ih =>
    simp only [trim]
    exact cut_mono μ _ (union_subset_union (ih _ _) (ih _ _))

theorem trim_sub (k j : ℕ) (I : Cell) : trim μ a k j I ⊆ I.region :=
  trim_anti μ a j I (Nat.zero_le k)

theorem trim_cost (ha : 0 ≤ a) (k j : ℕ) (I : Cell) :
    μ.real I.region - μ.real (trim μ a k j I) ≤ a * I.width * (2 / ((j:ℝ)+1)) := by
  induction k generalizing j I with
  | zero =>
    rw [trim, sub_self]
    have := I.pos
    positivity
  | succ k ih =>
    have hL := ih (j+1) I.left
    have hR := ih (j+1) I.right
    rw [Cell.width_left, Nat.cast_succ] at hL
    rw [Cell.width_right, Nat.cast_succ] at hR
    have hd := I.disj.mono (trim_sub μ a k (j+1) I.left) (trim_sub μ a k (j+1) I.right)
    have ht : 0 ≤ floorMass a j I := by
      have := I.pos
      unfold floorMass
      positivity
    have hcut := cut_cost μ ht (trim μ a k (j+1) I.left ∪ trim μ a k (j+1) I.right)
    rw [measureReal_union hd (trim_meas _ _ _ _ _)] at hcut
    have hsplit : μ.real I.region = μ.real I.left.region + μ.real I.right.region := by
      rw [← I.split, measureReal_union I.disj I.right.meas]
    have htel : 1 / ((j:ℝ)+1)^2 ≤ 2 / ((j:ℝ)+1) - 2 / ((j:ℝ)+1+1) := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have htel' := mul_le_mul_of_nonneg_left htel (mul_nonneg ha I.pos.le)
    rw [trim]
    rw [mul_one_div] at htel'
    unfold floorMass at hcut ⊢
    linarith only [hcut, htel', hsplit, hL, hR]

def core (j : ℕ) (I : Cell) : Set ℝ := ⋂ k, trim μ a k j I

omit [IsFiniteMeasure μ] in
theorem core_meas (j : ℕ) (I : Cell) : MeasurableSet (core μ a j I) :=
  MeasurableSet.iInter fun k => trim_meas μ a k j I

omit [IsFiniteMeasure μ] in
theorem core_sub (j : ℕ) (I : Cell) : core μ a j I ⊆ I.region :=
  iInter_subset (fun k => trim μ a k j I) 0

theorem trim_tendsto (j : ℕ) (I : Cell) :
    Tendsto (fun k => μ.real (trim μ a k j I)) atTop (𝓝 (μ.real (core μ a j I))) := by
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun k => (trim_meas μ a k j I).nullMeasurableSet) (trim_anti μ a j I)
    ⟨0, measure_ne_top _ _⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht

theorem core_cost (ha : 0 ≤ a) (I : Cell) :
    μ.real I.region - μ.real (core μ a 0 I) ≤ 2*a*I.width := by
  refine le_of_tendsto ((trim_tendsto μ a 0 I).const_sub (μ.real I.region))
    (Eventually.of_forall fun k => ?_)
  refine (trim_cost μ a ha k 0 I).trans ?_
  simp only [Nat.cast_zero, zero_add, div_one]
  exact le_of_eq (by ring)

theorem core_floor {j : ℕ} {I : Cell} (hne : (core μ a j I).Nonempty) :
    floorMass a j I ≤ μ.real (core μ a j I) := by
  apply ge_of_tendsto (trim_tendsto μ a j I)
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have he := hne.mono (iInter_subset (fun k => trim μ a k j I) (k+1))
  rw [trim] at he ⊢
  exact (cut_kept μ he).2

theorem core_split {j : ℕ} {I : Cell} (hne : (core μ a j I).Nonempty) :
    core μ a j I = core μ a (j+1) I.left ∪ core μ a (j+1) I.right := by
  have he (k : ℕ) : trim μ a (k+1) j I =
      trim μ a k (j+1) I.left ∪ trim μ a k (j+1) I.right := by
    have h := hne.mono (iInter_subset (fun k => trim μ a k j I) (k+1))
    rw [trim] at h ⊢
    exact (cut_kept μ h).1
  ext x
  constructor
  · intro hx
    have hh (k : ℕ) := (show x ∈ trim μ a k (j+1) I.left ∪ trim μ a k (j+1) I.right by
      rw [← he]
      exact mem_iInter.mp hx (k+1))
    rcases (show x ∈ I.left.region ∪ I.right.region by
      rw [I.split]
      exact core_sub μ a _ _ hx) with hl | hr
    · left
      exact mem_iInter.mpr fun k => (hh k).resolve_right
        (fun h => disjoint_left.mp I.disj hl (trim_sub μ a _ _ _ h))
    · right
      exact mem_iInter.mpr fun k => (hh k).resolve_left
        (fun h => disjoint_left.mp I.disj (trim_sub μ a _ _ _ h) hr)
  · intro hx
    apply mem_iInter.mpr
    intro k
    apply trim_anti μ a j I (Nat.le_succ k)
    change x ∈ trim μ a (k+1) j I
    rw [he]
    exact (union_subset_union (iInter_subset _ k) (iInter_subset _ k)) hx

theorem trace {root I : Cell} {j : ℕ} (h : Desc root j I) :
    (core μ a 0 root ∩ I.region).Nonempty →
    core μ a 0 root ∩ I.region = core μ a j I := by
  induction h with
  | here =>
    intro _
    exact inter_eq_left.mpr (core_sub _ _ _ _)
  | @left j I h ih =>
    rintro ⟨x, hx, hx'⟩
    have hp := ih ⟨x, hx, I.left_sub hx'⟩
    have he := core_split μ a (j := j) (I := I) (hp ▸ (show
      (core μ a 0 root ∩ I.region).Nonempty from ⟨x, hx, I.left_sub hx'⟩))
    rw [← inter_eq_right.mpr I.left_sub, ← inter_assoc, hp, he, union_inter_distrib_right,
      inter_eq_left.mpr (core_sub μ a _ _), (I.disj.symm.mono_left (core_sub μ a _ _)).inter_eq,
      union_empty]
  | @right j I h ih =>
    rintro ⟨x, hx, hx'⟩
    have hp := ih ⟨x, hx, I.right_sub hx'⟩
    have he := core_split μ a (j := j) (I := I) (hp ▸ (show
      (core μ a 0 root ∩ I.region).Nonempty from ⟨x, hx, I.right_sub hx'⟩))
    rw [← inter_eq_right.mpr I.right_sub, ← inter_assoc, hp, he, union_inter_distrib_right,
      inter_eq_left.mpr (core_sub μ a _ _), (I.disj.mono_left (core_sub μ a _ _)).inter_eq,
      empty_union]

theorem occupied {root I : Cell} {j : ℕ} (h : Desc root j I)
    (hpos : 0 < μ.real (core μ a 0 root ∩ I.region)) :
    floorMass a j I ≤ μ.real (core μ a 0 root ∩ I.region) := by
  have hn : (core μ a 0 root ∩ I.region).Nonempty := by
    by_contra ht
    rw [not_nonempty_iff_eq_empty.mp ht, measureReal_empty] at hpos
    exact lt_irrefl _ hpos
  have he := trace μ a h hn
  rw [he] at hn ⊢
  exact core_floor _ _ hn

end Anderson.Pruning
