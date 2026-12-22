module

public import General.Ledger

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A deletion can be described on the ambient space with masked rows,
or on the subtype of live ports. The embeddings commute with kernel
updates and with restriction of the edge weights. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {L : Finset I} {x : I}

def narrow (s : S45.State I) (L : Finset I) : S45.State L :=
  ⟨S45.restrict s.g L,fun i => s.r i.val⟩

theorem Data.narrow_live (D : Data I) (L : Finset I) :
    narrow ((D.live L).ambient D.r) L = (D.live L).state D.r := by
  change S45.State.mk (S45.restrict (mask (D.live L).live (D.live L).g) L)
      (fun i => D.r i.val) = S45.State.mk (S45.restrict (D.live L).g L) (fun i => D.r i.val)
  rw [← D.masked L]

theorem surv_iff (i : I) : i ∈ survivors x ↔ i ≠ x := by simp [survivors]

def widen (hx : x ∈ L) : survivors (⟨x,hx⟩ : L) ↪ survivors x where
  toFun i := ⟨i.val.val,(surv_iff _).mpr (fun h => (surv_iff _).mp i.property (Subtype.ext h))⟩
  inj' := by
    intro i j h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : survivors x => z.val) h))

theorem widen_mem (hx : x ∈ L) (i : survivors (⟨x,hx⟩ : L)) :
    (widen hx i).val ∈ L := i.val.property

theorem widen_onto (hx : x ∈ L) (i : survivors x) (hi : i.val ∈ L) :
    ∃ j, widen hx j = i := by
  let j : L := ⟨i.val,hi⟩
  have hj : j ≠ ⟨x,hx⟩ := fun h => (surv_iff i.val).mp i.property (congrArg Subtype.val h)
  exact ⟨⟨j,(surv_iff _).mpr hj⟩,rfl⟩

theorem pad_delete {𝕜 : Type} [Zero 𝕜] (hx : x ∈ L)
    (A : Matrix (survivors x) (survivors x) 𝕜) :
    mask (L.erase x) (pad (survivors x) A) =
      pad L (pad (survivors (⟨x,hx⟩ : L)) (A.submatrix (widen hx) (widen hx))) := by
  ext i j
  by_cases hi : i ∈ L
  · by_cases hj : j ∈ L
    · by_cases hi' : i = x
      · subst i
        simp [mask,pad,hx,survivors]
      · by_cases hj' : j = x
        · subst j
          simp [mask,pad,hx,hj,hi,hi',survivors]
        · have hu : (⟨i,hi⟩ : L) ≠ ⟨x,hx⟩ := fun h => hi' (congrArg Subtype.val h)
          have hv : (⟨j,hj⟩ : L) ≠ ⟨x,hx⟩ := fun h => hj' (congrArg Subtype.val h)
          simp [mask,pad,S45.restrict,surv_iff,hi,hj,hi',hj',hu,hv,widen]
    · simp [mask,pad,hj,hi]
  · simp [mask,pad,hi]

theorem J_narrow (s : S45.State I) (t z : ℝ) (hx : x ∈ L) :
    mask (L.erase x) (Jinc t s x z) =
    pad L (Jinc t (narrow s L) ⟨x,hx⟩ z) := by
  unfold Jinc
  erw [pad_delete (𝕜 := ℂ) hx]
  rfl

theorem edge_narrow (s : S45.State I) (t z : ℝ) (hx : x ∈ L) :
    (Ledge t s x z).submatrix (widen hx) (widen hx) =
    Ledge t (narrow s L) ⟨x,hx⟩ z := rfl

end Anderson.Sweep
