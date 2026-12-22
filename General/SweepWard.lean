module

public import General.SweepMatrix

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Ward identity on the survivors of the deletion pass. Here there is
only one port at a site. No positive damping on an eliminated site is
required. See also Yao Xu, S45/DuplicationProof.lean, Apache 2.0. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def stepValue (r : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) (i : ι) : ℂ := ξ i + t * r i

def current (B : CMat ι) (r : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) (A : Finset ι) : LiveState ι :=
  ⟨A,mask A (matrix B (stepValue r ξ t) A)⁻¹⟩

theorem current_entry {B : CMat ι} {r : ι → ℂ} {ξ : ι → ℝ} {t : ℝ}
    {A : Finset ι} {i j : ι} (hi : i ∈ A) (hj : j ∈ A) :
    (current B r ξ t A).g i j = (matrix B (stepValue r ξ t) A)⁻¹ i j := by
  simp [current,mask,pad,restrict,hi,hj]

theorem current_state (B : CMat ι) (r : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) (A : Finset ι) :
    ((current B r ξ t A).state r).g =
      restrict ((matrix B (stepValue r ξ t) A)⁻¹) A := by
  apply Matrix.ext
  intro i j
  exact current_entry i.property j.property

theorem current_symm (B : CMat ι) (r : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) (A : Finset ι)
    (hs : B.IsSymm) : ((current B r ξ t A).state r).g.IsSymm := by
  rw [current_state]
  have h : (matrix B (stepValue r ξ t) A).IsSymm := hs.sub (Matrix.isSymm_diagonal _)
  have he : ((matrix B (stepValue r ξ t) A)⁻¹).IsSymm := by
    change ((matrix B (stepValue r ξ t) A)⁻¹)ᵀ = _
    rw [Matrix.transpose_nonsing_inv,h.eq]
  exact he.submatrix _

theorem change_im (r : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) (i : ι) :
    (stepValue r ξ t i).im = t * (r i).im := by simp [stepValue]

theorem no_reserve_ward (S : CMat ι) (r : ι → ℂ) (ξ : ι → ℝ) (t : ℝ)
    (ht : 0 < t) (hS : S.IsHermitian) (s : AndersonAC.S45.State ι)
    (hr : s.r = r) (hg : s.g.IsSymm)
    (hi : s.g * (S - Matrix.diagonal (stepValue r ξ t)) = 1) :
    s.ward t := by
  let A := S - Matrix.diagonal (stepValue r ξ t)
  let D := Matrix.diagonal (fun i => (s.p i : ℂ))
  have hd : Aᴴ - A = (2 * Complex.I) • ((t:ℂ) • D) := by
    rw [show A = S - Matrix.diagonal (stepValue r ξ t) from rfl,conjTranspose_sub,hS.eq]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [D, Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq,
        Matrix.smul_apply,smul_eq_mul,State.p,hr]
      rw [show S i i - star (stepValue r ξ t i) - (S i i - stepValue r ξ t i) =
        stepValue r ξ t i - star (stepValue r ξ t i) by abel,
        Complex.star_def,Complex.sub_conj,change_im]
      push_cast
      ring
    · simp [D,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hij,Ne.symm hij]
  have hdiff : s.g - s.gᴴ = (2 * Complex.I) • matrixIm s.g := by
    ext i j
    have hij : s.g j i = s.g i j := by simpa using congrFun (congrFun hg.eq i) j
    simp only [Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,matrixIm]
    rw [hij,Complex.star_def,Complex.sub_conj]
    push_cast
    ring
  have ha : Aᴴ * s.gᴴ = 1 := by rw [← Matrix.conjTranspose_mul,show s.g * A = 1 from hi]; simp
  have hε : (Real.sqrt t:ℂ) * (Real.sqrt t:ℂ) = t := by
    rw [← sq,← Complex.ofReal_pow,Real.sq_sqrt ht.le]
  have hmain : (2 * Complex.I) • (s.h t * D * (s.h t)ᴴ) =
      (2 * Complex.I) • matrixIm s.g := by
    calc
      _ = s.g * ((2 * Complex.I) • ((t:ℂ) • D)) * s.gᴴ := by
        simp only [State.h,Matrix.conjTranspose_smul,
          Complex.star_def,Complex.conj_ofReal,Matrix.mul_smul,Matrix.smul_mul]
        rw [smul_smul (Real.sqrt t:ℂ) (Real.sqrt t:ℂ),hε]
      _ = s.g * (Aᴴ - A) * s.gᴴ := by rw [hd]
      _ = s.g - s.gᴴ := by
        rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,ha,Matrix.mul_one,
          show s.g * A = 1 from hi,Matrix.one_mul]
      _ = _ := hdiff
  apply Matrix.ext
  intro i j
  have he := congrArg (fun M : CMat ι => M i j) hmain
  exact mul_left_cancel₀ (by norm_num : (2 * Complex.I : ℂ) ≠ 0) he

end Anderson.Sweep
