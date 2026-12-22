module

public import AndersonAC.MathImports
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A diagonal perturbation has at most one exceptional value once
the smaller principal minor is invertible. This is the one-site Schur
determinant identity on a finite set. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open Matrix
variable {ι : Type} [DecidableEq ι]

def splitOff (x : ι) (T : Finset ι) (hx : x ∈ T) : (↥(T.erase x) ⊕ Unit) ≃ ↥T where
  toFun := Sum.elim (fun a => ⟨a.val,Finset.mem_of_mem_erase a.property⟩)
    (fun _ => ⟨x,hx⟩)
  invFun a := if h : a.val = x then Sum.inr () else
    Sum.inl ⟨a.val,Finset.mem_erase.mpr ⟨h,a.property⟩⟩
  left_inv a := by
    cases a with
    | inl a => simp [(Finset.mem_erase.mp a.property).1]
    | inr _ => simp
  right_inv a := by
    by_cases h : a.val = x
    · simp [h]; exact Subtype.ext h.symm
    · simp [h]

theorem minor_unique (M : Matrix ι ι ℝ) (x : ι) (T : Finset ι) (hx : x ∈ T)
    (h : IsUnit ((M.submatrix (fun i : ↥(T.erase x) => i.val)
      (fun i : ↥(T.erase x) => i.val)).det))
    {u v : ℝ} (hu : ¬ IsUnit (((M + Matrix.diagonal (Pi.single x u)).submatrix
      (fun i : ↥T => i.val) (fun i : ↥T => i.val)).det))
    (hv : ¬ IsUnit (((M + Matrix.diagonal (Pi.single x v)).submatrix
      (fun i : ↥T => i.val) (fun i : ↥T => i.val)).det)) : u = v := by
  let A := M.submatrix (fun i : ↥(T.erase x) => i.val) (fun i : ↥(T.erase x) => i.val)
  let B := Matrix.of fun (i : ↥(T.erase x)) (_ : Unit) => M i.val x
  let C := Matrix.of fun (_ : Unit) (i : ↥(T.erase x)) => M x i.val
  let N := fun z => (M + Matrix.diagonal (Pi.single x z)).submatrix
    (fun i : ↥T => i.val) (fun i : ↥T => i.val)
  let e := splitOff x T hx
  have : Invertible A := Matrix.invertibleOfIsUnitDet _ h
  have hh (i : ↥(T.erase x)) : i.val ≠ x := (Finset.mem_erase.mp i.property).1
  have he (z : ℝ) : (N z).submatrix e e =
      Matrix.fromBlocks A B C (Matrix.of fun (_ _ : Unit) => M x x + z) := by
    ext a b
    cases a with
    | inl i =>
      cases b <;> simp [e,splitOff,N,A,B,Matrix.diagonal_apply,hh i]
    | inr _ =>
      cases b with
      | inl j => simp [e,splitOff,N,C,Ne.symm (hh j)]
      | inr _ => simp [e,splitOff,N]
  have hz (z : ℝ) (hn : ¬ IsUnit (N z).det) : M x x + z = (C * ⅟A * B) () () := by
    have h₀ := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hn)
    rw [← Matrix.det_submatrix_equiv_self e,he,Matrix.det_fromBlocks₁₁] at h₀
    have heq := (mul_eq_zero.mp h₀).resolve_left h.ne_zero
    rw [Matrix.det_unique,
      Matrix.sub_apply,Matrix.of_apply] at heq
    exact sub_eq_zero.mp heq
  exact add_left_cancel ((hz u hu).trans (hz v hv).symm)

end Anderson.Scheduling.Schedule.Replay
