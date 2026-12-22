module

public import General.PendingGeometry
public import General.MarkTrace

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A finite policy determined by the pending set before clearing.
Selection is constant on each connected component. Oversized
components are disjoint from the selected set. -/
noncomputable section
namespace Anderson.History.Snapshot
open AndersonAC.S78
open scoped Classical

variable {d m : ℕ} (P : Finset (Torus d m)) (j : ℕ)

def members (x : P) : Finset P :=
  Finset.univ.filter ((snapshotGraph d m P (separationRadius j)).Reachable x)

def cutoff (d j m : ℕ) := ⌊stageScale 1 j m ^ (-nu d)⌋₊

def small : Finset (Torus d m) :=
  (Finset.univ.filter (fun x : P => (members P j x).card ≤ cutoff d j m)).map
    (Function.Embedding.subtype _)

theorem mem_small (x : P) :
    x.val ∈ small P j ↔ (members P j x).card ≤ cutoff d j m := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp h
    have hh : y = x := Subtype.ext he
    subst y
    exact (Finset.mem_filter.mp hy).2
  · intro h
    exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem same_component {x y : P}
    (h : (snapshotGraph d m P (separationRadius j)).Reachable x y) :
    members P j x = members P j y := by
  ext z
  simp only [members,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun hx => h.symm.trans hx,fun hy => h.trans hy⟩

theorem small_closed {x y : P}
    (h : (snapshotGraph d m P (separationRadius j)).Reachable x y) :
    x.val ∈ small P j ↔ y.val ∈ small P j := by
  rw [mem_small,mem_small,same_component P j h]

theorem large_untouched (hd : 0 < d) {Ch : ℝ} (hCh : 1 ≤ Ch)
    (Q U : Finset (Torus d m)) (h : ∀ i ∈ P, i ∈ U ↔ i ∈ small P j)
    (hk : P \ U ⊆ Q) {x : Torus d m} (hx : x ∈ P \ U) :
    ∃ S : Finset (Torus d m), x ∈ S ∧ stageScale 1 j m ^ (-nu d) < (S.card : ℝ) ∧
      (∀ y ∈ S, y ∈ Q) ∧ (∀ y ∈ S,
        physicalDistance d m x y ≤ Ch * (4 : ℝ) ^ ((8 + nu d) * (j : ℝ))) := by
  obtain ⟨hp,hu⟩ := Finset.mem_sdiff.mp hx
  have hn := mt (h x hp).mpr hu
  refine large_piece (j := j) hd Ch hCh P Q x ⟨hp,?_,?_⟩
  · exact lt_of_not_ge (mt (mem_small P j ⟨x,hp⟩).mpr hn)
  · intro y hy he
    exact hk (Finset.mem_sdiff.mpr ⟨hy,fun hh =>
      hn ((small_closed P j he).mpr ((h y hy).mp hh))⟩)

end Anderson.History.Snapshot
