module

public import General.FiniteField
public import AndersonAC.S78.PhysicalCertificate

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Reconstruction of the full damped inverse from active data for any
real law. The block calculation adapts Yao Xu, AgentS78/Construction/
FinalCertificate.lean and S78/PhysicalCertificate.lean, Apache 2.0. -/
noncomputable section
namespace Anderson
open AndersonAC S78 S9
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem complement_unit {H : Matrix ι ι ℂ} {E : ℝ} (h : allPrincipalInvertible H E)
    (A : Finset ι) : IsUnit ((H - (E : ℂ) • 1).submatrix
      (fun i : {i // i ∉ A} => i.val) (fun i : {i // i ∉ A} => i.val)).det := by
  let T := Finset.univ \ A
  let e : {i // i ∉ A} ≃ T := Equiv.subtypeEquivRight fun i => by simp [T]
  let B := (H - (E : ℂ) • 1).submatrix (fun i : T => i.val) (fun i : T => i.val)
  have he : IsUnit (B.submatrix e e).det := by
    rw [Matrix.det_submatrix_equiv_self]
    exact B.isUnit_iff_isUnit_det.mp (h T)
  exact he

def EndpointControl (H : Matrix ι ι ℂ) (E t : ℝ) (b : CertificateBounds) : Prop :=
  ∃ (s : Endpoint ι) (r : ι → ℂ), IsDampedEndpoint s r t ∧
    s.M.submatrix (fun i : s.active => i.val) (fun i : s.active => i.val) =
      SolS78.activeSchur (H - (E : ℂ) • 1) s.active ∧
    Fintype.card ι ≤ 2 * s.active.card ∧
    (∀ i ∈ s.active, ‖r i‖ ≤ b.B ∧ b.pMin ≤ (r i).im ∧ (r i).im ≤ b.pMax) ∧
    ∀ i ∈ s.active, ‖s.g i i - r i‖ ≤ b.pMin - b.qMin

theorem EndpointControl.certificate {H : Matrix ι ι ℂ} {E t : ℝ} {b : CertificateBounds}
    (h : EndpointControl H E t b) (hi : allPrincipalInvertible H E) :
    matrixCertificate H E t b := by
  obtain ⟨s,r,hs,hphys,hcard,hr,hlag⟩ := h
  set A := s.active
  set B := H - (E : ℂ) • 1
  set η := (t : ℂ)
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
  have ht := complement_unit hi A
  have hc : SolS78.activeSchur C A =
      s.M.submatrix (fun i : A => i.val) (fun i : A => i.val) -
      η • Matrix.diagonal (fun i : A => r i.val) := by
    unfold SolS78.activeSchur at hphys ⊢
    rw [hTT, hAT, hTA, hAA, hphys]
    abel
  obtain ⟨G,hG,hG',hagree⟩ := SolS78.inverse_from_active_schur C A
    (s.g.submatrix (fun i : A => i.val) (fun i : A => i.val)) (by rw [hTT]; exact ht)
    (by rw [hc]; exact hs.2.2)
  refine ⟨A,r,G,hcard,hr,hG,hG',?_⟩
  intro i hmem
  have hdiag : G i i = s.g i i := hagree ⟨i,hmem⟩ ⟨i,hmem⟩
  rw [hdiag]
  have him : |(s.g i i).im - (r i).im| ≤ b.pMin - b.qMin := by
    simpa only [Complex.sub_im] using
      (Complex.abs_im_le_norm (s.g i i - r i)).trans (hlag i hmem)
  linarith [(abs_le.mp him).1,(hr i hmem).2.1]

end Anderson
