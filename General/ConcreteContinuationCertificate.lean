module

public import General.ConcreteContinuationEntry
public import General.LastLag

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Removing the final diagonal obligation. Constants depend only on a
bound for the pre-residual reference vector and the inverse of its
minimum imaginary part. The damping is half the input scale. -/
noncomputable section
namespace Anderson.Sweep

open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {C : ℝ}

def residualBounds (hc : 1 ≤ C) : S9.CertificateBounds where
  B := C
  pMin := 1/C
  pMax := C
  qMin := (1/C)/2
  B_nonneg := zero_le_one.trans hc
  pMin_pos := one_div_pos.mpr (zero_lt_one.trans_le hc)
  pMin_le_pMax := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hc)]
    nlinarith
  qMin_pos := half_pos (one_div_pos.mpr (zero_lt_one.trans_le hc))

/-- The diagonal of the full damped inverse is read directly from the
reserve ports. The terminal determinant is used only in this last step. -/
theorem residual_diagonal (hc : 1 ≤ C) :
    ∃ t₀ > 0, ∀ (I : Type) [Fintype I] [DecidableEq I]
      (H : CMat I) (E η : ℝ) (A : Finset I) (r : A → ℂ) (ξ : I → ℝ),
      0 < η → 2*η < t₀ → H.IsSymm → H.IsHermitian → S9.allPrincipalInvertible H E →
      Fintype.card I ≤ 2 * A.card →
      let D := split (H - (E:ℂ) • 1) A r ξ (2*η) (1/2)
      D.Physical C → D.Start → D.Successful →
      DiagonalControl H E η (residualBounds hc) A := by
  obtain ⟨t₀,ht₀,hfinal⟩ := SplitSweep.final_estimate hc
  refine ⟨t₀,ht₀,?_⟩
  intro I _ _ H E η A r ξ hη ht _ hh hall hsize D h h₀ hs
  let B := H - (E:ℂ) • 1
  let u := fun i : I => if hi : i ∈ A then r ⟨i,hi⟩ else 0
  have hu (i : A) : u i.val = r i := by simp [u,i.property]
  have hr (i : A) : ‖r i‖ ≤ C ∧ 1/C ≤ (r i).im := h.broad i
  have hup (i : I) (hi : i ∈ A) :
      ‖u i‖ ≤ C ∧ 1/C ≤ (u i).im ∧ (u i).im ≤ C := by
    rw [show u i = r ⟨i,hi⟩ from hu ⟨i,hi⟩]
    exact ⟨(hr _).1,(hr _).2,(Complex.im_le_norm _).trans (hr _).1⟩
  let v := fun i : I => (η:ℂ) * u i
  have hB : B.IsHermitian := hh.sub (by simp [Matrix.IsHermitian])
  have hc' : 0 < 1/C := one_div_pos.mpr (zero_lt_one.trans_le hc)
  have he (i : I) (hi : i ∈ A) : η * (1/C) ≤ (v i).im := by
    rw [show v i = (η:ℂ)*u i from rfl, Complex.im_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hup i hi).2.1 hη.le
  have hblock : S45.restrict (matrix B v A)⁻¹ A = D.finish⁻¹ := by
    rw [(inverse B v A hB (complement_unit hall A) (mul_pos hη hc') he).2]
    have heq : D.finish = SolS78.activeSchur B A - Matrix.diagonal (fun i : A => v i.val) := by
      change (split B A r ξ (2*η) (1/2)).finish = _
      rw [split_exit_matrix (show (1/2:ℝ)*(2*η) = η by ring)]
      simp only [v,hu]
    rw [heq]
  refine ⟨hsize,u,hup,?_⟩
  intro i hi
  have hentry : (matrix B v A)⁻¹ i i = D.finish⁻¹ ⟨i,hi⟩ ⟨i,hi⟩ :=
    congrArg (fun M : CMat A => M ⟨i,hi⟩ ⟨i,hi⟩) hblock
  change ‖(matrix B v A)⁻¹ i i - u i‖ ≤ _
  rw [hentry,show u i = r ⟨i,hi⟩ from hu ⟨i,hi⟩]
  exact (hfinal A D h ht h₀ hs ⟨i,hi⟩).2

end Anderson.Sweep
