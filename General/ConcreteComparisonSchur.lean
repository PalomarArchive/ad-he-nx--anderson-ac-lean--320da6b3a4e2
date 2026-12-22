module

public import General.SweepData
public import AndersonAC.S78.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The partial potential is the original potential on terminals and
zero on live sites. Its Schur complement is real symmetric, and damping
it by the active reference vector recovers the actual sweep inverse. -/
noncomputable section
namespace Anderson.Sweep.Data
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (D : Data I) (L : Finset I)

def partialSchur : CMat L :=
  SolS78.activeSchur (matrix D.B (fun i => (D.ξ i : ℂ)) L) L

theorem partialSchur_eq :
    D.partialSchur L = SolS78.activeSchur D.B L - Matrix.diagonal (fun i : L => (D.ξ i.val : ℂ)) :=
  (active_damping _ _ _).2

theorem partialSchur_symm : (D.partialSchur L).IsSymm := by
  let U := D.B.submatrix (fun i : {i // i ∉ L} => i.val) (fun i : L => i.val)
  have he : D.B.submatrix (fun i : L => i.val) (fun i : {i // i ∉ L} => i.val) = Uᵀ := by
    apply Matrix.ext
    intro i j
    exact (D.symmetric.apply i.val j.val).symm
  have ht : (terminal D.B L).IsSymm := D.symmetric.submatrix _
  rw [partialSchur_eq]
  refine Matrix.IsSymm.sub ?_ (Matrix.isSymm_diagonal _)
  unfold SolS78.activeSchur
  rw [he]
  refine Matrix.IsSymm.sub (D.symmetric.submatrix _) ?_
  change (Uᵀ * (terminal D.B L)⁻¹ * U)ᵀ = Uᵀ * (terminal D.B L)⁻¹ * U
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, ht.eq, Matrix.mul_assoc]

theorem partialSchur_real : ∀ i j, D.partialSchur L i j = D.partialSchur L j i ∧
    (D.partialSchur L i j).im = 0 := by
  have hh : (D.partialSchur L).IsHermitian := by
    rw [partialSchur_eq]
    refine (hermitian_schur D.hermitian L).sub ?_
    simp [Matrix.IsHermitian]
  intro i j
  have he := (D.partialSchur_symm L).apply i j
  refine ⟨he.symm, Complex.conj_eq_iff_im.mp ?_⟩
  have h := hh.apply i j
  rw [he] at h
  exact h

theorem partialSchur_inverse :
    ((D.live L).state D.r).g =
      S78.resetInverse (D.partialSchur L) (fun i : L => D.r i.val) D.t := by
  unfold S78.resetInverse
  rw [active_inverse, partialSchur_eq]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [cost, stepValue, sub_add_eq_sub_sub]
  · simp [h]

end Anderson.Sweep.Data

