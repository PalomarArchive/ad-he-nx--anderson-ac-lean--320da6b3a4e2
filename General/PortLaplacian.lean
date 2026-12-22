module

public import General.PortDelete

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! No boundary weight is lost by restricting the Laplacian. Every
edge exiting the old live set has weight zero in the ambient increment. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {L : Finset I} {x : I}

theorem restrict_laplacian {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : J ↪ I) (B : RMat I)
    (hB : ∀ i j, (¬ ∃ k, e k = j) → B (e i) j = 0) :
    (laplacian B).submatrix e e = laplacian (B.submatrix e e) := by
  ext i j
  simp only [Matrix.submatrix_apply,laplacian,e.injective.eq_iff]
  split
  · have he : ∑ k, (if k = e i then (0 : ℝ) else B (e i) k) =
        ∑ k ∈ Finset.univ.map e, (if k = e i then (0 : ℝ) else B (e i) k) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro k _ hk
      have h : ¬∃ j, e j = k := by simpa using hk
      simp [hB i k h]
    rw [he,Finset.sum_map]
    simp only [e.injective.eq_iff]
  · rfl

theorem outer_edge (a : LiveState I) (t z : ℝ) (r : I → ℂ) (i j : survivors x)
    (hj : j.val ∉ a.live) : Ledge t (a.ambient r) x z i j = 0 := by
  have hh (k : I) : (a.ambient r).h t k j.val = 0 := by
    by_cases hk : k ∈ a.live <;> simp [S45.State.h,LiveState.ambient,mask,pad,hj,hk]
  simp [Ledge,S45.State.F,entryAbsSquare,hh]

theorem L_narrow (a : LiveState I) (t z : ℝ) (r : I → ℂ) (hx : x ∈ a.live) :
    mask (a.live.erase x) (Linc t (a.ambient r) x z) =
    pad a.live (Linc t (narrow (a.ambient r) a.live) ⟨x,hx⟩ z) := by
  unfold Linc
  rw [pad_delete hx,restrict_laplacian,edge_narrow]
  intro i j h
  exact outer_edge a t z r _ _ (fun hj => h (widen_onto hx j hj))

end Anderson.Sweep
