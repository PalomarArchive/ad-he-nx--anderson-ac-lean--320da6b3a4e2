module

public import General.PortLag

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The full row proxy is the normalized change over surviving columns.
When the pivot itself leaves, its proxy freezes at the old value.
Adapted from the row calculation in Xu's TileCoreA2Transfer (Apache 2.0). -/
noncomputable section
namespace Anderson.Sweep.Data
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {L : Finset I} {x : I} (D : Data I)

theorem ambient_row (L : Finset I) (i j : L) :
    ((D.live L).ambient D.r).h D.t i.val j.val =
    ((D.live L).state D.r).h D.t i j := by
  change (Real.sqrt D.t : ℂ) * (mask (D.live L).live (D.live L).g i.val j.val) = _
  rw [← D.masked L]
  rfl

theorem row_update (hx : x ∈ L) (i j : L.erase x) :
    let s := (D.live L).state D.r
    let u := (afterDrop hx i).val
    let v := (afterDrop hx j).val
    ((D.live (L.erase x)).ambient D.r).h D.t i.val j.val =
      s.h D.t u v - gamma D.t s ⟨x,hx⟩ (D.ξ x) * s.h D.t u ⟨x,hx⟩ * s.h D.t ⟨x,hx⟩ v := by
  dsimp only
  rw [D.ambient_row _ i j]
  have hs : (Real.sqrt D.t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr D.ht)
  have he (a c b f d : ℂ) :
      (Real.sqrt D.t : ℂ) * (a - c * b * f / d) =
      (Real.sqrt D.t : ℂ) * a - c / ((Real.sqrt D.t : ℂ)*d) *
        ((Real.sqrt D.t : ℂ) * b) * ((Real.sqrt D.t : ℂ) * f) := by
    by_cases hd : d = 0
    · simp [hd]
    · field_simp [hs,hd]
  change (Real.sqrt D.t : ℂ) * ((D.live (L.erase x)).state D.r).g i j = _
  rw [D.dropped_entry hx i j]
  unfold deleteState
  exact he _ _ _ _ _

theorem row_drop (hx : x ∈ L) (u : I) :
    (if u ∈ L.erase x then (∑ j ∈ L.erase x,
      (‖((D.live (L.erase x)).ambient D.r).h D.t u j‖^4 -
       ‖((D.live L).ambient D.r).h D.t u j‖^4)) / rowCap D.t else 0) =
    if hu : u ∈ L then
      fourthProxy D.t ((D.live L).state D.r) Finset.univ ⟨u,hu⟩ ⟨x,hx⟩ (D.ξ x) / rowCap D.t
    else 0 := by
  by_cases hu : u ∈ L
  · rw [dif_pos hu]
    by_cases h : u = x
    · subst u
      simp [fourthProxy]
    · have h1 : u ∈ L.erase x := Finset.mem_erase.mpr ⟨h,hu⟩
      have h2 : (⟨u,hu⟩ : (D.live L).live) ≠ ⟨x,hx⟩ :=
        fun e => h (congrArg Subtype.val e)
      rw [if_pos h1,fourthProxy,if_neg h2]
      congr 1
      rw [← Finset.sum_coe_sort (L.erase x),
        ← Finset.sum_coe_sort ((Finset.univ : Finset (D.live L).live).erase ⟨x,hx⟩)]
      refine Fintype.sum_equiv (afterDrop hx) _ _ ?_
      intro j
      have ha := D.row_update hx ⟨u,h1⟩ j
      have hb := D.ambient_row L ⟨u,hu⟩ (afterDrop hx j).val
      exact congrArg₂ (· - ·) (congrArg (fun z : ℂ => ‖z‖^4) ha)
        (congrArg (fun z : ℂ => ‖z‖^4) hb)
  · simp [hu]

end Anderson.Sweep.Data
