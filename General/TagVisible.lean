module

public import General.TagFiltration
public import General.PreBirth

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Enter the preliminary order after the tag test. The test itself
is allowed in the initial history for the numerical pass. -/
noncomputable section
namespace Anderson.Scheduling.Order
open MeasureTheory Set Split Seeds OAI.Anderson
open scoped Classical

variable {b : ℕ → ℕ} {I ι : Type} [DecidableEq I] [Fintype I] [Nonempty I]
variable [DecidableEq ι] [Fintype ι] (O : Order b I) (e : I ↪ ι)

theorem initial_of_unseen {V : Finset ι} (hv : ∀ i ∈ O.sites, e i ∈ V)
    {R : Set (Trial b ι)} (hR : MeasurableSet R) (hu : Unseen V R)
    (hi : ∀ n, ∀ u v : Fin (b (O.index n)+1), (exchange (O.index n) u v) ⁻¹' R = R) :
    MeasurableSet[O.tagFiltration e 0] R := by
  refine ⟨hR,fun n _ => hi n,?_⟩
  intro i z s x h
  have hh : e i ∈ V := hv i h
  obtain ⟨S,hS,B,hB,hseen⟩ := hu z.1.1
  have he : onSites S (insertStream (e i) ((z,x),s)).2 =
      onSites S (insertStream (e i) ((z,0),s)).2 := by
    funext j
    have hj : j.val ≠ e i := by
      intro hji
      apply Finset.disjoint_left.mp hS j.property
      rwa [hji]
    simp [onSites,insertStream,replace,hj]
  change ((insertStream (e i) ((z,x),s)).2 ∈ Prod.mk z.1.1 ⁻¹' R) ↔
    ((insertStream (e i) ((z,0),s)).2 ∈ Prod.mk z.1.1 ⁻¹' R)
  rw [← hseen,mem_preimage,mem_preimage,he]

theorem same_tags {d m : ℕ} {x y : Torus d m → Input} (h : ∀ i, (x i).1 = (y i).1)
    (V : Finset (Torus d m)) (r : ℕ) :
    x ∈ tagFailure V r ↔ y ∈ tagFailure V r := by
  have he (S : Finset (Torus d m)) (k : ℕ) :
      x ∈ many (rarity d) S k ↔ y ∈ many (rarity d) S k := by
    rw [many_iff,many_iff]
    have hh : S.filter (fun i => x i ∈ tagged (rarity d)) =
        S.filter (fun i => y i ∈ tagged (rarity d)) := by
      apply Finset.filter_congr
      intro i _
      simp only [tagged,mem_preimage,h i]
    rw [hh]
  simp only [tagFailure,pathFailure,mem_union,mem_setOf_eq,he]

theorem tag_test_known {d m : ℕ} (e : I ↪ Torus d m) (V : Finset (Torus d m)) (r : ℕ) :
    MeasurableSet[O.tagFiltration e 0] (Prod.snd ⁻¹' tagFailure V r) := by
  refine ⟨measurable_snd (tag_measurable V r),fun _ _ _ _ => rfl,?_⟩
  intro i z s x _
  refine same_tags (x := (insertStream (e i) ((z,x),s)).2)
    (y := (insertStream (e i) ((z,0),s)).2) ?_ V r
  intro j
  by_cases hj : j = e i <;> simp [insertStream,replace,hj]

end Anderson.Scheduling.Order
