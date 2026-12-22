module

public import General.Terminal
public import AndersonAC.S9Fin.Dissipative
public import AndersonAC.S45.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial deletion pass without a reserve. Terminal sites already have
their true potential. On each active site subtract its true potential
and install the damping. The arguments use the actual terminal block
even when the active set has been selected adaptively. Block identities
adapted from Yao Xu, S9Fin/Columns and AgentS78/Construction/FinalCertificate,
Apache 2.0. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def matrix (B : CMat ι) (r : ι → ℂ) (A : Finset ι) :=
  B - Matrix.diagonal (fun i => if i ∈ A then r i else 0)

def terminal (B : CMat ι) (A : Finset ι) :=
  B.submatrix (fun i : {i // i ∉ A} => i.val) (fun i : {i // i ∉ A} => i.val)

theorem hermitian_schur {B : CMat ι} (hB : B.IsHermitian) (A : Finset ι) :
    (SolS78.activeSchur B A).IsHermitian := by
  let U := B.submatrix (fun i : {i // i ∉ A} => i.val) (fun i : A => i.val)
  have he : B.submatrix (fun i : A => i.val) (fun i : {i // i ∉ A} => i.val) = Uᴴ := by
    ext i j
    exact (hB.apply i j).symm
  have ht : (terminal B A).IsHermitian := hB.submatrix _
  unfold SolS78.activeSchur
  rw [he]
  exact (hB.submatrix _).sub (Matrix.isHermitian_conjTranspose_mul_mul U ht.inv)

theorem active_damping (B : CMat ι) (r : ι → ℂ) (A : Finset ι) :
    terminal (matrix B r A) A = terminal B A ∧
    SolS78.activeSchur (matrix B r A) A = SolS78.activeSchur B A -
      Matrix.diagonal (fun i : A => r i.val) := by
  let η := (1:ℂ)
  let C := B - η • Matrix.diagonal (fun i => if i ∈ A then r i else 0)
  have hC : ∀ i j, C i j = B i j - η * (if i = j then (if i ∈ A then r i else 0) else 0) := by
    intro i j
    simp only [C, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
  have hTT : C.submatrix (fun i : {i // i ∉ A} => i.val) (fun i : {i // i ∉ A} => i.val) =
      B.submatrix (fun i : {i // i ∉ A} => i.val) (fun i : {i // i ∉ A} => i.val) := by
    ext i j
    simp only [Matrix.submatrix_apply, hC, if_neg i.property]
    simp
  have hAT : C.submatrix (fun i : A => i.val) (fun i : {i // i ∉ A} => i.val) =
      B.submatrix (fun i : A => i.val) (fun i : {i // i ∉ A} => i.val) := by
    ext i j
    have : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
    simp only [Matrix.submatrix_apply, hC, if_neg this]
    simp
  have hTA : C.submatrix (fun i : {i // i ∉ A} => i.val) (fun i : A => i.val) =
      B.submatrix (fun i : {i // i ∉ A} => i.val) (fun i : A => i.val) := by
    ext i j
    have : i.val ≠ j.val := fun h => i.property (h ▸ j.property)
    simp only [Matrix.submatrix_apply, hC, if_neg this]
    simp
  have hAA : C.submatrix (fun i : A => i.val) (fun i : A => i.val) =
      B.submatrix (fun i : A => i.val) (fun i : A => i.val) -
        η • Matrix.diagonal (fun i : A => r i.val) := by
    ext i j
    simp only [Matrix.submatrix_apply, hC, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [i.property]
    · have : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [hij, this]
  have hm : matrix B r A = C := by simp [C,η,matrix]
  rw [hm]
  refine ⟨hTT,?_⟩
  unfold SolS78.activeSchur
  rw [hTT,hAT,hTA,hAA,show η = 1 from rfl,one_smul]
  abel

theorem inverse (B : CMat ι) (r : ι → ℂ) (A : Finset ι)
    (hB : B.IsHermitian) (hT : IsUnit (terminal B A).det)
    {p : ℝ} (hp : 0 < p) (hr : ∀ i ∈ A, p ≤ (r i).im) :
    IsUnit (matrix B r A) ∧ restrict ((matrix B r A)⁻¹) A =
      (SolS78.activeSchur B A - Matrix.diagonal (fun i : A => r i.val))⁻¹ := by
  let S := SolS78.activeSchur B A - Matrix.diagonal (fun i : A => r i.val)
  have hu : IsUnit S := by
    simpa [S] using SolS9.damped_isUnit _ (hermitian_schur hB A) 1 p
      (by norm_num) hp (fun i : A => r i.val) (fun i => hr i.val i.property)
  obtain ⟨ht,hs⟩ := active_damping B r A
  have hi : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hu
  obtain ⟨G,hl,hg,he⟩ := SolS78.inverse_from_active_schur (matrix B r A) A S⁻¹
    (by change IsUnit (terminal (matrix B r A) A).det; rwa [ht])
    (by rw [hs]; exact ⟨Matrix.mul_nonsing_inv S hi,Matrix.nonsing_inv_mul S hi⟩)
  have hdet := Matrix.isUnit_det_of_right_inverse hl
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdet,?_⟩
  have heq : (matrix B r A)⁻¹ = G := by
    calc
      _ = (matrix B r A)⁻¹ * (matrix B r A * G) := by rw [hl,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hdet,Matrix.one_mul]
  rw [heq]
  exact Matrix.ext he

end Anderson.Sweep
