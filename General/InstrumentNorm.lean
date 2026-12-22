module

public import General.Instrument

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Exact operator norms of the four observed blocks. Entry and
complexification estimates from Yao Xu, TileCoreA3, Apache 2.0. -/
noncomputable section
namespace Anderson.Sweep.Instrument
open Matrix AndersonAC AndersonAC.S45 AndersonAC.Monitor
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
theorem entry_le_l2 {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ 𝕜) (i : ι) (k : κ) : ‖A i k‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single k (1 : 𝕜))
  rw [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le
    ((EuclideanSpace.equiv ι 𝕜).symm (A *ᵥ (EuclideanSpace.single k (1 : 𝕜)))) i
  convert this using 2
  simp

theorem real_le_complex {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ≤ ‖A.map (fun a => (a : ℂ))‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h := Matrix.l2_opNorm_mulVec (A.map (fun a => (a : ℂ)))
    ((EuclideanSpace.equiv ι ℂ).symm (fun i => ((x i : ℝ) : ℂ)))
  have e1 : ‖(EuclideanSpace.equiv ι ℂ).symm (fun i => ((x i : ℝ) : ℂ))‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp
  rw [e1] at h
  refine le_trans (le_of_eq ?_) h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  have hc : ((A.map fun a => (a : ℂ)) *ᵥ fun i => ((x.ofLp i : ℝ) : ℂ)) i =
      (((A *ᵥ x.ofLp) i : ℝ) : ℂ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem scalarDilation_norm_ge (u : ℂ) : ‖u‖ ≤ ‖scalarDilation u‖ := by
  have := entry_le_l2 (scalarDilation u) 0 1
  simpa [scalarDilation] using this

theorem scalarBlock_norm_ge (a : ℝ) : |a| ≤ ‖scalarBlock a‖ := by
  have := entry_le_l2 (scalarBlock a) 0 0
  simpa [scalarBlock, Complex.norm_real, Real.norm_eq_abs] using this


variable {I : Type} [Fintype I] [DecidableEq I] {n D : ℕ}
variable (B : Matrix I (Fin n) ℝ) (u : Packet I)

theorem kernel_norm (R : Finset I) (e : R ⊕ R ↪ Fin D) :
    ‖(Instrument.kernel R e).observe B u‖ = ‖S45.restrict u.1 R‖ := by
  change ‖padInto D e (dilation (compressJ R R (S45.restrict u.1 R)))‖ = _
  rw [padInto_norm _ _ e.injective,dilation_norm]
  congr 1
  ext i j
  simp [compressJ,S45.restrict,pad,i.property,j.property]

theorem laplace_norm (e : Fin n ⊕ Fin n ↪ Fin D) :
    ‖(Instrument.laplace e).observe B u‖ = ‖pullback B u.2.1‖ := by
  change ‖padInto D e (dilation ((pullback B u.2.1).map (fun a : ℝ => (a : ℂ))))‖ = _
  rw [padInto_norm _ _ e.injective,dilation_norm]
  exact le_antisymm (real_map_complex_norm_le _) (real_le_complex _)

theorem lag_norm (w : I) (e : Fin 2 ↪ Fin D) :
    ‖(Instrument.lag w e).observe B u‖ = ‖u.2.2.1 w‖ := by
  change ‖padInto D e (scalarDilation (u.2.2.1 w))‖ = _
  rw [padInto_norm _ _ e.injective]
  exact le_antisymm (scalarDilation_norm_le _) (scalarDilation_norm_ge _)

theorem row_norm (w : I) (e : Fin 2 ↪ Fin D) :
    ‖(Instrument.row w e).observe B u‖ = |u.2.2.2 w| := by
  change ‖padInto D e (scalarBlock (u.2.2.2 w))‖ = _
  rw [padInto_norm _ _ e.injective]
  exact le_antisymm (scalarBlock_norm_le _) (scalarBlock_norm_ge _)

end Anderson.Sweep.Instrument
