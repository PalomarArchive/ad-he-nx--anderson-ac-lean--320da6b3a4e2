module

public import General.ConcreteTracePosition

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Locality of a physical Schur update. The row solving the old
terminal system extends by zero to the enlarged terminal system whenever
the row is farther than one collapsed edge from all new terminals.
Uniqueness in the new system then identifies the two Schur rows. -/
noncomputable section
namespace Anderson.Sweep
open AndersonAC AndersonAC.S78 AndersonAC.AgentS78Geo Scheduling
open scoped Matrix
variable {d m : ℕ} (p : Potential (Torus d m)) (E : ℝ)

def shiftedGrid := Potential.grid p.V - (E:ℂ) • 1

def terminalMatrix := (shiftedGrid p E).submatrix
  (fun i : {i // i ∉ p.live} => i.val) (fun i : {i // i ∉ p.live} => i.val)

theorem grid_hop (i j : Torus d m) (h : i ≠ j) :
    shiftedGrid p E i j = ((CT.hopMatrix d m i j : ℝ) : ℂ) := by
  simp only [shiftedGrid,Potential.grid,CT.hopMatrix,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply_ne h,ite_eq_right h]
  push_cast
  rw [smul_zero,add_zero,sub_zero,neg_inj]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> simp

theorem grid_adj {i j : Torus d m} (h : i ≠ j) (hne : shiftedGrid p E i j ≠ 0) :
    (nnGraph d m).Adj i j := by
  apply CT.hopMatrix_adj
  intro he
  exact hne (by rw [grid_hop p E i j h,he]; simp)

namespace Schur

def row (i : Torus d m) : {x // x ∉ p.live} → ℂ :=
  (fun x : {x // x ∉ p.live} => shiftedGrid p E i x.val) ᵥ* (terminalMatrix p E)⁻¹

def extend (i x : Torus d m) := if h : x ∉ p.live then row p E i ⟨x,h⟩ else 0

theorem extend_sum (f : Torus d m → ℂ) (i : Torus d m) {U : Finset (Torus d m)}
    (hU : U ⊆ p.live) :
    (∑ x : {x // x ∉ U}, extend p E i x.val * f x.val) =
      ∑ x : {x // x ∉ p.live}, row p E i x * f x.val := by
  let g := fun x => extend p E i x * f x
  have he (V : Finset (Torus d m)) :
      ∑ x ∈ Vᶜ, g x = ∑ x : {x // x ∉ V}, g x.val :=
    Finset.sum_subtype _ (fun _ => Finset.mem_compl) _
  have hs : ∑ x ∈ p.liveᶜ, g x = ∑ x ∈ Uᶜ, g x := by
    refine Finset.sum_subset (Finset.compl_subset_compl.mpr hU) ?_
    intro x _ hx
    simp [g,extend,show ¬x ∉ p.live from fun h => hx (Finset.mem_compl.mpr h)]
  rw [he,he] at hs
  refine hs.symm.trans (Finset.sum_congr rfl ?_)
  intro x _
  simp [g,extend,x.property]

theorem row_solve (hunit : IsUnit (terminalMatrix p E).det) (i : Torus d m)
    (x : {x // x ∉ p.live}) :
    (∑ y : {y // y ∉ p.live}, row p E i y * shiftedGrid p E y.val x.val) =
      shiftedGrid p E i x.val := by
  change (row p E i ᵥ* terminalMatrix p E) x = _
  rw [row,Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hunit,Matrix.vecMul_one]

theorem row_support (i : Torus d m) (hi : i ∈ p.live) (y : {y // y ∉ p.live})
    (hne : row p E i y ≠ 0) :
    terminalDistance (nnGraph d m) p.liveᶜ i y.val = 0 := by
  let D := terminalDistance (nnGraph d m) p.liveᶜ
  have hconn : (nnGraph d m).Connected := SolS78.nnGraph_connected_proof
  have hne' : (∑ x : {x // x ∉ p.live}, shiftedGrid p E i x.val *
      (terminalMatrix p E)⁻¹ x y) ≠ 0 := hne
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  have hix : i ≠ x.val := fun h => x.property (h ▸ hi)
  have h₀ : D i x.val = 0 := terminalDistance_adj_terminal _ _
    (grid_adj p E hix (left_ne_zero_of_mul hx)) (Or.inr (Finset.mem_compl.mpr x.property))
  have he : D i x.val = D i y.val := by
    refine CT.inv_supported_on_class (terminalMatrix p E)
      (fun a b => D i a.val = D i b.val) (fun _ => rfl) ?_ x y (right_ne_zero_of_mul hx)
    intro w a b hab
    by_cases h : a = b
    · subst b; rfl
    have h₁ : D a.val b.val = 0 := terminalDistance_adj_terminal _ _
      (grid_adj p E (fun e => h (Subtype.ext e)) hab) (Or.inl (Finset.mem_compl.mpr a.property))
    have h₂ : D b.val a.val = 0 := by
      unfold D
      rw [terminalDistance_symm hconn]
      exact h₁
    have ha := terminalDistance_triangle hconn p.liveᶜ i a.val b.val
    have hb := terminalDistance_triangle hconn p.liveᶜ i b.val a.val
    change D i b.val ≤ D i a.val + D a.val b.val at ha
    change D i a.val ≤ D i b.val + D b.val a.val at hb
    rw [show D i a.val = D i b.val by linarith]
  exact he.symm.trans h₀

variable {p E} {p' : Potential (Torus d m)}
  (hsub : p'.live ⊆ p.live)
  (hval : ∀ i, i ∉ (p.live \ p'.live) → p.V i = p'.V i)

include hval in
theorem grid_unchanged (E : ℝ) (i : Torus d m) (hi : i ∉ (p.live \ p'.live)) (x : Torus d m) :
    shiftedGrid p E i x = shiftedGrid p' E i x := by
  simp only [shiftedGrid,Potential.grid,Matrix.sub_apply,hval i hi]

include hval hsub in
theorem extended_row (hunit : IsUnit (terminalMatrix p E).det)
    (hunit' : IsUnit (terminalMatrix p' E).det)
    (i : Torus d m) (hi : i ∈ p.live)
    (hfar : ∀ o ∈ p.live \ p'.live, 1 < terminalDistance (nnGraph d m) p.liveᶜ i o) :
    row p' E i = fun x => extend p E i x.val := by
  have hconn : (nnGraph d m).Connected := SolS78.nnGraph_connected_proof
  have hnot : i ∉ p.live \ p'.live := by
    intro h
    have := hfar i h
    rw [terminalDistance_self] at this
    norm_num at this
  let v : {x // x ∉ p'.live} → ℂ := fun x => extend p E i x.val
  have hsolve : v ᵥ* terminalMatrix p' E =
      fun x : {x // x ∉ p'.live} => shiftedGrid p' E i x.val := by
    funext x
    change (∑ y : {y // y ∉ p'.live}, extend p E i y.val * shiftedGrid p' E y.val x.val) = _
    rw [extend_sum p E (fun y => shiftedGrid p' E y x.val) i hsub,← grid_unchanged hval E i hnot]
    by_cases hx : x.val ∈ p.live
    · have hdist := hfar x.val (Finset.mem_sdiff.mpr ⟨hx,x.property⟩)
      have hz : shiftedGrid p E i x.val = 0 := by
        by_contra hn
        have hne : i ≠ x.val := fun h => hnot (h.symm ▸ Finset.mem_sdiff.mpr ⟨hx,x.property⟩)
        exact (not_le.mpr hdist) (terminalDistance_adj_le_one _ _ (grid_adj p E hne hn))
      rw [hz]
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : row p E i y = 0
      · rw [hy,zero_mul]
      have hxy : y.val ≠ x.val := fun h => y.property (h.symm ▸ hx)
      have hyx : shiftedGrid p' E y.val x.val = 0 := by
        by_contra hn
        have h₁ := row_support p E i hi y hy
        have h₂ := terminalDistance_adj_le_one _ p.liveᶜ (grid_adj p' E hxy hn)
        have h₃ := terminalDistance_triangle hconn p.liveᶜ i y.val x.val
        linarith
      rw [hyx,mul_zero]
    · refine (Finset.sum_congr rfl ?_).trans (row_solve p E hunit i ⟨x.val,hx⟩)
      intro y _
      rw [← grid_unchanged hval E y.val (fun h => y.property (Finset.mem_sdiff.mp h).1)]
  unfold row
  rw [← hsolve,Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ hunit',Matrix.vecMul_one]

end Schur

variable {p E} {p' : Potential (Torus d m)} {t : ℝ}
  {s s' : Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem Positioned.row (h : Positioned p E t s r)
    (i j : Torus d m) (hi : i ∈ p.live) (hj : j ∈ p.live) :
    s.M i j = shiftedGrid p E i j -
      ∑ y : {x // x ∉ p.live}, Schur.row p E i y * shiftedGrid p E y.val j := by
  have hm := h.matrix
  rw [h.active] at hm
  change S45.restrict s.M p.live ⟨i,hi⟩ ⟨j,hj⟩ = _
  rw [hm,SolS78.activeSchur,Matrix.sub_apply,Matrix.mul_apply]
  rfl

theorem Positioned.schur_row (h : Positioned p E t s r) (h' : Positioned p' E t s' r)
    (hsub : p'.live ⊆ p.live)
    (hval : ∀ i, i ∉ (p.live \ p'.live) → p.V i = p'.V i)
    (hunit : IsUnit (terminalMatrix p E).det) (hunit' : IsUnit (terminalMatrix p' E).det)
    (i : Torus d m) (hi : i ∈ s.active)
    (hfar : ∀ o ∈ s.active \ s'.active,
      1 < terminalDistance (nnGraph d m) (Finset.univ \ s.active) i o)
    (j : Torus d m) (hj : j ∈ s'.active) : s.M i j = s'.M i j := by
  rw [h.active] at hi
  rw [h'.active] at hj
  rw [h.active,h'.active,← Finset.compl_eq_univ_sdiff] at hfar
  have hnot : i ∉ p.live \ p'.live := by
    intro h
    have := hfar i h
    rw [terminalDistance_self] at this
    norm_num at this
  rw [h.row i j hi (hsub hj),h'.row i j (show i ∈ p'.live by
      by_contra hn; exact hnot (Finset.mem_sdiff.mpr ⟨hi,hn⟩)) hj,
    Schur.extended_row hsub hval hunit hunit' i hi hfar,
    Schur.extend_sum p E (fun y => shiftedGrid p' E y j) i hsub,
    Schur.grid_unchanged hval E i hnot]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [Schur.grid_unchanged hval E y.val (fun h => y.property (Finset.mem_sdiff.mp h).1)]

end Anderson.Sweep
