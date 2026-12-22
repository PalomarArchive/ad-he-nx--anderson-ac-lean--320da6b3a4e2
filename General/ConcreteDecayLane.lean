module

public import General.ConcreteDecayDuring

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Compact the clearing lane to the actual successful nonempty groups.
The order is the fixed chronological order of the represented sites.
Every intermediate live set agrees with a chronological replay prefix,
including when the wave has no successful group. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT
open scoped Classical

structure Lane (d m : ℕ) where
  j : ℕ
  A : Sites d m
  L : Sites d m
  M : Inspections d m
  F : Sites d m
  positive : 1 ≤ j
  subset : A ⊆ L

namespace Lane
variable {d m : ℕ} (X : Lane d m)

def success : Sites d m := Finset.univ.filter fun z => z ∉ X.F ∧ (group X.j X.A z).Nonempty
def times := X.success.image (atSite X.j 1)
abbrev length := X.times.card
def timestamp : Fin X.length ↪o ℕ := X.times.orderEmbOfFin rfl
def anchor (a : Fin X.length) := (decode d m (X.timestamp a)).2
def cut (a : Fin (X.length+1)) :=
  if h : a.val < X.length then X.timestamp ⟨a.val,h⟩ else atSite X.j 2 (0 : Torus d m)
def excluded (n : ℕ) : Sites d m :=
  X.F ∪ Finset.univ.filter fun y => n ≤ atSite X.j 1 y
def active (a : Fin (X.length+1)) : Sites d m :=
  X.L \ removed X.j X.A X.L X.M (X.excluded (X.cut a))
def change (a : Fin X.length) := footprint X.j X.A X.L X.M (X.anchor a)

theorem anchor_properties (a : Fin X.length) :
    X.anchor a ∈ X.success ∧ atSite X.j 1 (X.anchor a) = X.timestamp a := by
  have hh : X.timestamp a ∈ X.times := X.times.orderEmbOfFin_mem rfl a
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hh
  have ha : X.anchor a = x := by rw [anchor,← he,atSite,Equiv.apply_symm_apply]
  rw [ha]
  exact ⟨hx,he⟩

theorem distinct : Function.Injective X.anchor := by
  intro a b he
  exact X.timestamp.injective (by rw [← (X.anchor_properties a).2,
    ← (X.anchor_properties b).2,he])

theorem find {z : Torus d m} (hz : z ∈ X.success) : ∃ a, X.anchor a = z := by
  have hh : atSite X.j 1 z ∈ X.times := Finset.mem_image_of_mem _ hz
  have hr : atSite X.j 1 z ∈ Set.range X.timestamp := by
    rw [timestamp,Finset.range_orderEmbOfFin]
    exact hh
  obtain ⟨a,ha⟩ := hr
  exact ⟨a,by rw [anchor,ha,atSite,Equiv.apply_symm_apply]⟩

theorem cut_last : X.cut (Fin.last X.length) = atSite X.j 2 (0 : Torus d m) := by
  simp [cut]

theorem cut_before (a : Fin X.length) :
    X.cut a.castSucc = atSite X.j 1 (X.anchor a) := by
  simp [cut,a.isLt,(X.anchor_properties a).2]

theorem earlier_iff (b : Fin X.length) (a : Fin (X.length+1)) :
    atSite X.j 1 (X.anchor b) < X.cut a ↔ b.val < a.val := by
  induction a using Fin.lastCases with
  | last =>
    rw [cut_last]
    exact iff_of_true (earlier _ _ (Or.inr ⟨rfl,by decide⟩)) b.isLt
  | cast a =>
    rw [cut_before,(X.anchor_properties a).2,(X.anchor_properties b).2]
    exact X.timestamp.lt_iff_lt

theorem good (a : Fin X.length) :
    X.anchor a ∉ X.F ∧ (group X.j X.A (X.anchor a)).Nonempty :=
  (Finset.mem_filter.mp (X.anchor_properties a).1).2

theorem mem_active (a : Fin (X.length+1)) (x : Torus d m) :
    x ∈ X.active a ↔ x ∈ X.L ∧ ∀ b : Fin X.length, b.val < a.val → x ∉ X.change b := by
  rw [active,Finset.mem_sdiff,mem_removed _ _ _ _ _ X.positive]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro hn b hb hx
    refine hn ⟨X.anchor b,Finset.notMem_union.mpr ⟨(X.good b).1,?_⟩,hx⟩
    exact fun h => (not_le.mpr ((X.earlier_iff b a).mpr hb)) (Finset.mem_filter.mp h).2
  · rintro h ⟨z,hz,hx⟩
    obtain ⟨hz',ht⟩ := Finset.notMem_union.mp hz
    obtain ⟨y,hy,_⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b,hb⟩ := X.find (z := z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz',y,hy⟩)
    subst z
    refine h b ((X.earlier_iff b a).mp (lt_of_not_ge ?_)) hx
    exact fun hu => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)

theorem first : X.active 0 = X.L := by
  ext x
  simp [mem_active]

theorem last : X.active (Fin.last X.length) = X.L \ removed X.j X.A X.L X.M X.F := by
  have h : X.excluded (X.cut (Fin.last X.length)) = X.F := by
    ext x
    have hh := earlier x (0 : Torus d m) (j := X.j) (j' := X.j) (k := 1) (k' := 2)
      (Or.inr ⟨rfl,by decide⟩)
    simp [excluded,cut_last,not_le.mpr hh]
  rw [active,h]

theorem next (a : Fin X.length) :
    X.active a.succ = X.active a.castSucc \ X.change a := by
  ext x
  rw [Finset.mem_sdiff,mem_active,mem_active,Fin.val_succ,Fin.val_castSucc]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx,fun b hb => h b (by omega)⟩,h a (by omega)⟩
  · rintro ⟨⟨hx,h⟩,ha⟩
    refine ⟨hx,fun b hb => ?_⟩
    by_cases he : b = a
    · exact he.symm ▸ ha
    exact h b (by omega)

theorem nested (a : Fin X.length) : X.active a.succ ⊆ X.active a.castSucc := by
  rw [next]
  exact Finset.sdiff_subset

theorem disjoint {a b : Fin X.length} (hne : a ≠ b) : Disjoint (X.change a) (X.change b) :=
  footprint_disjoint _ _ _ _ X.positive (fun h => hne (X.distinct h))

theorem available (a : Fin X.length) : X.change a ⊆ X.active a.castSucc := by
  intro x hx
  refine (X.mem_active _ _).mpr ⟨?_,fun b hb =>
    Finset.disjoint_left.mp (X.disjoint (show a ≠ b by intro e; subst b; exact (lt_irrefl _ hb))) hx⟩
  rcases (mem_footprint X.j X.A X.L X.M x (X.anchor a)).mp hx with h|h
  · exact X.subset (core_sub _ _ (Finset.mem_filter.mp h).1)
  exact (Finset.mem_sdiff.mp h.2.1).1

theorem diff (a : Fin X.length) :
    X.active a.castSucc \ X.active a.succ = X.change a := by
  rw [next]
  ext x
  have : x ∈ X.change a → x ∈ X.active a.castSucc := fun h => X.available a h
  simp only [Finset.mem_sdiff]
  tauto

theorem nonempty (a : Fin X.length) : (X.change a).Nonempty := by
  obtain ⟨x,hx⟩ := (X.good a).2
  exact ⟨x,(mem_footprint _ _ _ _ _ _).mpr (Or.inl hx)⟩

end Lane
end Anderson.Scheduling.Schedule.Replay.Metric
