module

public import General.PortDelete

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The inverse defining lag changes its index type at a pivot. The
identity uses conjugation by an equivalence even when the defining
matrix is singular. Inspired by Xu's TileCoreA2Transfer (Apache 2.0). -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {L : Finset I} {x : I}

def afterDrop (hx : x ∈ L) : (L.erase x) ≃ survivors (⟨x,hx⟩ : L) where
  toFun i :=
    ⟨⟨i.val,(Finset.mem_erase.mp i.property).2⟩,(surv_iff _).mpr
      (fun h => (Finset.mem_erase.mp i.property).1 (congrArg Subtype.val h))⟩
  invFun j :=
    ⟨j.val.val,Finset.mem_erase.mpr ⟨fun h => (surv_iff _).mp j.property
      (Subtype.ext h),j.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem lag_transport {J : Type} [Fintype J] [DecidableEq J] (e : J ≃ I)
    (s : S45.State I) (u : S45.State J) (t : ℝ)
    (hg : ∀ i j, u.g i j = s.g (e i) (e j)) (hr : ∀ i, u.r i = s.r (e i))
    (i : J) : u.lag t i = s.lag t (e i) := by
  have hK : 1 - u.K t = (1 - s.K t).submatrix e e := by
    ext a b
    simp [S45.State.K,S45.State.h,Blueprint.entrywiseSquare,Matrix.one_apply,
      e.injective.eq_iff,hg]
  have hraw : u.rawLag = s.rawLag ∘ e := by
    ext j
    simp [S45.State.rawLag,hg,hr]
  simp only [S45.State.lag,S45.State.P]
  rw [hK,Matrix.inv_submatrix_equiv,hraw,Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

namespace Data
variable (D : Data I)

theorem dropped_entry (hx : x ∈ L) (i j : L.erase x) :
    ((D.live (L.erase x)).state D.r).g i j =
      (deleteState D.t ((D.live L).state D.r) ⟨x,hx⟩ (D.ξ x)).g
      (afterDrop hx i) (afterDrop hx j) := by
  change (D.live (L.erase x)).g i.val j.val = _
  rw [(D.step hx).update]
  have hi : i.val ∈ (D.live (L.erase x)).live := i.property
  have hj : j.val ∈ (D.live (L.erase x)).live := j.property
  simp only [mask,pad,hi,hj,↓reduceDIte,S45.restrict,Matrix.submatrix_apply]
  rfl

theorem lag_drop (hx : x ∈ L) (u : I) :
    (if u ∈ L.erase x then (D.live (L.erase x)).ambientLag D.t D.r u -
       (D.live L).ambientLag D.t D.r u else 0) =
     if hu : u ∈ L then
       lagInc D.t ((D.live L).state D.r) ⟨x,hx⟩ (D.ξ x) ⟨u,hu⟩ else 0 := by
  have hl : (D.live L).live = L := rfl
  have hl' : (D.live (L.erase x)).live = L.erase x := rfl
  by_cases hu : u ∈ L
  · rw [dif_pos hu]
    by_cases h : u = x
    · subst u
      simp [lagInc,survivors]
    · have h1 : u ∈ L.erase x := Finset.mem_erase.mpr ⟨h,hu⟩
      have h2 : (⟨u,hu⟩ : L) ∈ survivors (⟨x,hx⟩ : L) :=
        (surv_iff _).mpr (fun e => h (congrArg Subtype.val e))
      rw [if_pos h1,LiveState.ambientLag,LiveState.ambientLag,lagInc]
      rw [dif_pos (show u ∈ (D.live (L.erase x)).live from h1),
        dif_pos (show u ∈ (D.live L).live from hu),
        dif_pos (show (⟨u,hu⟩ : (D.live L).live) ∈ survivors (⟨x,hx⟩ : (D.live L).live) from h2)]
      exact congrArg₂ (· - ·) (lag_transport (afterDrop hx) _ _ _ (D.dropped_entry hx)
        (fun _ => rfl) ⟨u,h1⟩) rfl
  · simp [hu]

end Data
end Anderson.Sweep
