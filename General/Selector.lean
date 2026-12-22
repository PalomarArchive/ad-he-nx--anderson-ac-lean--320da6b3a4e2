module

public import AndersonAC.MathImports

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Modified to import only the Mathlib modules needed here.

/-! Selection from a finite probability vector by a single uniform coordinate.
The branch may depend on the state, and may have zero probability. -/
noncomputable section
namespace Anderson.Seeds
open MeasureTheory Set
open scoped ENNReal

def unitSeed : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitSeed where
  measure_univ := by
    rw [unitSeed, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num

structure Selector {ι : Type} (p : ι → ℝ) where
  select : ℝ → ι
  measurable : ∀ i, MeasurableSet {u | select u = i}
  mass : ∀ i, unitSeed.real {u | select u = i} = p i

variable {ι : Type} [Fintype ι] (p : ι → ℝ)

theorem intervals [LinearOrder ι] (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ B : ι → Set ℝ, (∀ i, MeasurableSet (B i)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, unitSeed.real (B i) = p i := by
  let L (i : ι) := Finset.univ.filter (fun j => j < i)
  let a (i : ι) := ∑ j ∈ L i, p j
  let B (i : ι) := Ioc (a i) (a i + p i)
  have he (i : ι) : a i + p i = ∑ j ∈ insert i (L i), p j := by
    rw [Finset.sum_insert (by simp [L]), add_comm]
  have sep {i j : ι} (h : i < j) : a i + p i ≤ a j := by
    rw [he]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rw [Finset.mem_insert] at hk
      change k ∈ Finset.univ.filter (fun z => z < j)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hk with rfl | hk
      · exact h
      · exact (Finset.mem_filter.mp hk).2.trans h
    · exact fun k _ _ => hp k
  have hd {i j : ι} (h : i < j) : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_lt.mpr (hx.2.trans (sep h))) hy.1
  refine ⟨B,fun _ => measurableSet_Ioc,fun i j h => ?_,fun i => ?_⟩
  · rcases lt_or_gt_of_ne h with h | h
    · exact hd h
    · exact (hd h).symm
  · have hlo : 0 ≤ a i := Finset.sum_nonneg fun j _ => hp j
    have hhi : a i+p i ≤ 1 := by
      rw [← hs, he]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hp j)
    have hsub : B i ⊆ Ioc (0:ℝ) 1 := fun x hx => ⟨hlo.trans_lt hx.1,hx.2.trans hhi⟩
    rw [unitSeed, measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub]
    simp [B, Real.volume_real_Ioc, max_eq_left (hp i)]

theorem selector_exists (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    Nonempty (Selector p) := by
  classical
  have hn : Nonempty ι := by
    by_contra ht
    haveI : IsEmpty ι := not_nonempty_iff.mp ht
    simp at hs
  let i₀ := Classical.choice hn
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨B,hB,hd,hm⟩ := intervals p hp hs
  let f (u : ℝ) := if h : ∃ i, u ∈ B i then h.choose else i₀
  let S (i : ι) : Set ℝ := {u | f u = i}
  have sub (i : ι) : B i ⊆ S i := by
    intro u hu
    have he : ∃ j, u ∈ B j := ⟨i,hu⟩
    change f u = i
    rw [show f u = _ from dif_pos he]
    by_contra hj
    exact (disjoint_left.mp (hd _ _ hj)) he.choose_spec hu
  have meas (i : ι) : MeasurableSet (S i) := by
    have hh : S i = B i ∪ if i = i₀ then (⋃ j, B j)ᶜ else ∅ := by
      ext u
      constructor
      · intro hu
        change f u = i at hu
        by_cases he : ∃ j, u ∈ B j
        · rw [← hu,show f u = _ from dif_pos he]
          exact Or.inl he.choose_spec
        · rw [show f u = _ from dif_neg he] at hu
          rw [if_pos hu.symm]
          exact Or.inr fun hx => he (mem_iUnion.mp hx)
      · rintro (hu | hu)
        · exact sub i hu
        · split at hu
          next he =>
            have h : ¬∃ j, u ∈ B j := fun hx => hu (mem_iUnion.mpr hx)
            change f u = i
            exact (dif_neg h).trans he.symm
          · exact hu.elim
    rw [hh]
    exact (hB i).union (by split; exact (MeasurableSet.iUnion hB).compl; exact MeasurableSet.empty)
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    intro i j h
    exact disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi) hj)
  have he : ⋃ i, S i = univ := eq_univ_of_forall fun u => mem_iUnion.mpr ⟨f u,rfl⟩
  have hall : ∑ i, p i = ∑ i, unitSeed.real (S i) := by
    rw [hs, ← measureReal_iUnion_fintype hdis meas, he, probReal_univ]
  have hle (i : ι) (_ : i ∈ Finset.univ) : p i ≤ unitSeed.real (S i) :=
    (hm i).symm.le.trans (measureReal_mono (sub i))
  refine ⟨f,meas,fun i => ?_⟩
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hall i (Finset.mem_univ _)).symm

end Anderson.Seeds
