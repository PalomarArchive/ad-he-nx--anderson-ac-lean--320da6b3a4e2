module

public import General.SweepMatrix
public import General.Terminal

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Reconstruction of the final endpoint from a real physical
Hamiltonian and bounds on the diagonal of its damped inverse.
No inverse relation or auxiliary Schur matrix is assumed. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45 AndersonAC.S78
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {B : CMat I} {A : Finset I}

theorem symm_schur (h : B.IsSymm) (A : Finset I) : (SolS78.activeSchur B A).IsSymm := by
  let V := B.submatrix (fun i : {i // i ∉ A} => i.val) (fun i : A => i.val)
  have he : B.submatrix (fun i : A => i.val) (fun i : {i // i ∉ A} => i.val) = Vᵀ := by
    ext i j
    exact h.apply j i
  have ht : (terminal B A).IsSymm := h.submatrix _
  have hinv : ((terminal B A)⁻¹).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_nonsing_inv,ht.eq]
  unfold SolS78.activeSchur
  rw [he]
  refine (h.submatrix _).sub ?_
  change (Vᵀ * (terminal B A)⁻¹ * V)ᵀ = _
  rw [Matrix.transpose_mul,Matrix.transpose_mul,transpose_transpose,hinv.eq,Matrix.mul_assoc]
  rfl

theorem real_schur (h : B.IsSymm) (hh : B.IsHermitian) (A : Finset I) :
    ∀ i j, pad A (SolS78.activeSchur B A) i j = pad A (SolS78.activeSchur B A) j i ∧
      (pad A (SolS78.activeSchur B A) i j).im = 0 := by
  have hs := symm_schur h A
  have hr := hermitian_schur hh A
  intro i j
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ A
    · simp only [pad,dif_pos hi,dif_pos hj]
      have he := hs.apply (⟨j,hj⟩ : A) (⟨i,hi⟩ : A)
      have hz := congrArg Complex.im (hr.apply ⟨i,hi⟩ ⟨j,hj⟩)
      simp only [Complex.star_def,Complex.conj_im] at hz
      exact ⟨he,by linarith [congrArg Complex.im he]⟩
    · simp [pad,hi,hj]
  · by_cases hj : j ∈ A <;> simp [pad,hi,hj]

def finalEndpoint (B : CMat I) (r : I → ℂ) (t : ℝ) (A : Finset I) : Endpoint I where
  active := A
  M := pad A (SolS78.activeSchur B A)
  g := mask A ((matrix B (fun i => (t:ℂ) * r i) A)⁻¹)

theorem final_block (A : Finset I) (M : CMat A) :
    (pad A M).submatrix (fun i : A => i.val) (fun i : A => i.val) = M := by
  ext i j
  simp [pad,i.property,j.property]

theorem final_damped {p t : ℝ} {r : I → ℂ} (ht : 0 < t) (hp : 0 < p)
    (h : B.IsSymm) (hh : B.IsHermitian) (hi : IsUnit (terminal B A).det)
    (hr : ∀ i ∈ A, p ≤ (r i).im) :
    IsDampedEndpoint (finalEndpoint B r t A) r t := by
  let S := SolS78.activeSchur B A - (t:ℂ) • Matrix.diagonal (fun i : A => r i.val)
  let v := fun i => (t:ℂ) * r i
  have hu : IsUnit S := SolS9.damped_isUnit _ (hermitian_schur hh A) t p ht hp
    (fun i : A => r i.val) (fun i => hr i.val i.property)
  have hd := S.isUnit_iff_isUnit_det.mp hu
  have hl (i : I) (hi : i ∈ A) : t*p ≤ (v i).im := by
    simpa [v] using mul_le_mul_of_nonneg_left (hr i hi) ht.le
  have hinv := (inverse B v A hh hi (mul_pos ht hp) hl).2
  have he : Matrix.diagonal (fun i : A => v i.val) =
      (t : ℂ) • Matrix.diagonal (fun i : A => r i.val) := by
    ext i j
    by_cases hij : i = j <;> simp [v,hij]
  rw [he] at hinv
  refine ⟨real_schur h hh A,?_,?_⟩
  · intro i j hnot
    change i ∉ A ∨ j ∉ A at hnot
    rcases hnot with hi|hj
    · simp [finalEndpoint,mask,pad,hi]
    · by_cases hi : i ∈ A <;> simp [finalEndpoint,mask,pad,hi,hj]
  · dsimp only [finalEndpoint,mask]
    rw [final_block,final_block,hinv]
    exact ⟨Matrix.mul_nonsing_inv S hd,Matrix.nonsing_inv_mul S hd⟩

end Anderson.Sweep
