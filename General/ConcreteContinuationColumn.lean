module

public import General.ConcreteContinuationMatches
public import General.ConcreteContinuationRecurrence
public import General.ConcreteContinuationOrdinary
public import General.ConcreteContinuationStage
public import General.ConcreteDecaySchur

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A resolvent column of the final physical endpoint solves the heat
column recurrence with an error supported on the core. This argument
does not require any intermediate inverse of a true terminal block. -/
noncomputable section
namespace Anderson.Sweep.HeatChange
open Matrix AndersonAC AndersonAC.S78
open scoped Matrix Classical

variable {I : Type} [Fintype I] [DecidableEq I]

theorem column_of_update {A A' : Matrix I I ℂ} {U : Finset I} {w : I → ℂ}
    (hu : IsUnit A) (hu' : IsUnit A') (he : A' = A + Matrix.diagonal w)
    (hw : ∀ i ∉ U, w i = 0) (j : U) :
    Column Finset.univ (S45.restrict A⁻¹ U) (fun x => w x.val)
      (fun x => A'⁻¹ x.val j.val) j := by
  have hh : A'⁻¹ = A⁻¹ - A⁻¹ * Matrix.diagonal w * A'⁻¹ := by
    have h₁ := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hu)
    have h₂ := Matrix.mul_nonsing_inv A' (A'.isUnit_iff_isUnit_det.mp hu')
    have h₃ : A⁻¹ * A' * A'⁻¹ = A⁻¹ := by rw [Matrix.mul_assoc,h₂,mul_one]
    rw [show A⁻¹ * A' = A⁻¹ * A + A⁻¹ * Matrix.diagonal w by rw [he,Matrix.mul_add],
      h₁,Matrix.add_mul,one_mul] at h₃
    exact eq_sub_of_add_eq h₃
  intro i _
  have hx := congrFun (congrFun hh i.val) j.val
  rw [Matrix.sub_apply,Matrix.mul_apply] at hx
  simp only [Matrix.mul_diagonal,mul_assoc] at hx
  dsimp only
  rw [hx]
  change A⁻¹ i.val j.val - _ = A⁻¹ i.val j.val - _
  congr 1
  let f (k : I) := A⁻¹ i.val k * (w k * A'⁻¹ k j.val)
  change ∑ k, f k = ∑ k : U, f k.val
  rw [Finset.sum_coe_sort U f]
  exact (Finset.sum_subset (Finset.subset_univ U) (fun k _ hk => by simp [f,hw k hk])).symm

variable {Ω : Type} [MeasurableSpace Ω] {d m : ℕ} {t E c : ℝ} {U : Finset (Torus d m)}
  {B : Finset U} {a : Ω → U → ℂ} {G : Ω → Matrix U U ℂ}
  {order : U ≃ Fin (Fintype.card U)}
  {q : S6.StoppedTrial (Ω := Ω) B t a G order} {ω : Ω}
  {p p' : Potential (Torus d m)} {s s' : Endpoint (Torus d m)} {r : Torus d m → ℂ}

def damp (p : Potential (Torus d m)) (E t : ℝ) (r : Torus d m → ℂ) :=
  matrix (shiftedGrid p E) (fun i => (t:ℂ)*r i) p.live

def deltaAt (p p' : Potential (Torus d m)) (t : ℝ) (r : Torus d m → ℂ) (i : Torus d m) :=
  (p'.V i:ℂ) - (p.V i:ℂ) + (if i ∈ p.live then (t:ℂ)*r i else 0) -
    (if i ∈ p'.live then (t:ℂ)*r i else 0)

theorem damp_update (p p' : Potential (Torus d m)) (E t : ℝ) (r : Torus d m → ℂ) :
    damp p' E t r = damp p E t r + Matrix.diagonal (deltaAt p p' t r) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [damp,shiftedGrid,matrix,Potential.grid,deltaAt]
    ring
  · simp [damp,shiftedGrid,matrix,Potential.grid,hij]

theorem damp_columns (hp : Positioned p E t s r) (hu : IsUnit (terminalMatrix p E).det)
    (ht : 0 < t) (hc : 0 < c) (hr : ∀ i, c ≤ (r i).im) :
    IsUnit (damp p E t r) ∧ ∀ i ∈ p.live, ∀ j ∈ p.live, (damp p E t r)⁻¹ i j = s.g i j := by
  have hh : (shiftedGrid p E).IsHermitian :=
    (grid_hermitian p.V).sub (by simp [Matrix.IsHermitian])
  have hr' (i) (_ : i ∈ p.live) : t*c ≤ ((t:ℂ)*r i).im := by
    simpa using mul_le_mul_of_nonneg_left (hr i) ht.le
  obtain ⟨hu₁,he⟩ := inverse _ _ _ hh hu (mul_pos ht hc) hr'
  have he' : S45.restrict (damp p E t r)⁻¹ p.live =
      (activeState (shiftedGrid p E) p.live (fun i => r i.val) t).g := he
  rw [← hp.active,shiftedGrid,activeState_eq hp.damped hp.matrix] at he'
  refine ⟨hu₁,fun i hi j hj => ?_⟩
  exact congrFun (congrFun he' ⟨i,hp.active.symm ▸ hi⟩) ⟨j,hp.active.symm ▸ hj⟩

namespace Matches
variable (h : Matches q ω p p' s r)
include h

theorem delta_support (x : Torus d m) (hx : x ∉ U) : deltaAt p p' t r x = 0 := by
  have h₁ : x ∉ p.live := h.active ▸ hx
  have h₂ : x ∉ p'.live := fun hi => hx (h.nested hi)
  have he := h.unchanged x (by simp [h₁])
  simp [deltaAt,h₁,h₂,he]

theorem delta_pivot (k : ℕ) (hk : k < q.stop ω) :
    deltaAt p p' t r (q.pivot k ω) = (q.residual k ω:ℂ) + (t:ℂ)*a ω (q.pivot k ω) := by
  have h₁ : (q.pivot k ω).val ∈ p.live := h.active ▸ (q.pivot k ω).property
  simp [deltaAt,h₁,h.removed k hk,h.edit k hk,h.ref]

theorem delta_end (x : U) (hx : x ∈ (q.state (q.stop ω) ω).active) (hb : x ∉ B) :
    deltaAt p p' t r x = 0 := by
  have h₁ : x.val ∈ p.live := h.active ▸ x.property
  have h₂ := (h.survivor x).mpr ⟨hx,hb⟩
  have he := h.unchanged x.val (by simp [h₂])
  simp [deltaAt,h₁,h₂,he]

theorem final_column (hp : Positioned p E t s r) (hp' : Positioned p' E t s' r)
    (hu : IsUnit (terminalMatrix p E).det) (hu' : IsUnit (terminalMatrix p' E).det)
    (ht : 0 < t) (hc : 0 < c) (hr : ∀ i, c ≤ (r i).im)
    (j : U) (hj : j.val ∈ p'.live) (i : U) (hi : i.val ∈ p'.live) :
    let M := (q.state (q.stop ω) ω).hatG
    let V := (damp p' E t r)⁻¹
    s'.g i j - M i j =
      ∑ b : B, M i b.val * (-(deltaAt p p' t r b.val) * V b.val j) := by
  intro M V
  obtain ⟨h₁,hg⟩ := damp_columns hp hu ht hc hr
  obtain ⟨h₂,hg'⟩ := damp_columns hp' hu' ht hc hr
  have hA : S45.restrict (damp p E t r)⁻¹ U = G ω := by
    ext x y
    exact (hg x (h.active ▸ x.property) y (h.active ▸ y.property)).trans (h.start x y).symm
  have hcol := column_of_update h₁ h₂ (damp_update p p' E t r) h.delta_support j
  rw [hA] at hcol
  have ha (x : U) : 0 < (a ω x).im := by rw [h.ref]; exact hc.trans_le (hr _)
  have hh := heat_column q ω ht ha _ _ j (fun k hk => h.survivor_at k hk j hj)
    h.delta_pivot hcol _ le_rfl i ((h.survivor i).mp hi).1
  dsimp only at hh
  rw [hg' i hi j hj] at hh
  let f (x : U) := M i x * (deltaAt p p' t r x * V x j)
  have hsub : ∑ x ∈ B, f x = ∑ x ∈ (q.state (q.stop ω) ω).active, f x := by
    exact Finset.sum_subset (q.state _ _).core_active (fun x hx hb => by
      simp [f,h.delta_end x hx hb])
  change s'.g i j = M i j - ∑ x ∈ (q.state (q.stop ω) ω).active, f x at hh
  rw [← hsub,← Finset.sum_coe_sort B f] at hh
  rw [hh,sub_right_comm,sub_self,zero_sub]
  simp [f]

end Matches
end Anderson.Sweep.HeatChange
