module

public import General.ConcreteContinuationScatter
public import AndersonAC.S6.Projection

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The scattering change on the surviving coordinates has range in
the original core cross block. This follows from the one-sided column
representation alone, without any invertibility requirement inside the
core. -/
noncomputable section
namespace Anderson.Sweep.HeatChange
open Matrix AndersonAC AndersonAC.S6
open scoped Matrix Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {B A : Finset I}
  {t : ℝ} {a : I → ℂ} {g g' : Matrix I I ℂ}

def cut (A : Finset I) (M : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => if i ∈ A ∧ j ∈ A then M i j else 0

def scatterChange (A : Finset I) (t : ℝ) (a : I → ℂ) (g g' : Matrix I I ℂ) :=
  cut A (scattering t a g' - scattering t a g)

theorem cut_restrict (A : Finset I) (M : Matrix I I ℂ) :
    S45.restrict (cut A M) A = S45.restrict M A := by
  ext i j
  simp [S45.restrict,cut]

theorem cut_norm (A : Finset I) (M : Matrix I I ℂ) :
    ‖cut A M‖ = ‖S45.restrict M A‖ := by
  rw [← cut_restrict]
  symm
  refine AgentS78.norm_submatrix_of_support _ Subtype.val_injective _ ?_
  intro i j h
  unfold cut
  exact ite_eq_right (fun hi => h.elim (fun h => h ⟨i,hi.1⟩ rfl) (fun h => h ⟨j,hi.2⟩ rfl))

theorem scatter_change_norm (h : Regular A t a g) (h' : Regular A t a g') :
    ‖scatterChange A t a g g'‖ ≤ 2 := by
  rw [scatterChange,cut_norm]
  change ‖S45.restrict (scattering t a g') A - S45.restrict (scattering t a g) A‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add h'.2 h.2).trans (by norm_num))

theorem scatter_change_symm (h : Regular A t a g) (h' : Regular A t a g') :
    (scatterChange A t a g g').IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  unfold scatterChange cut
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ A
    · simp only [hi,hj,and_self,ite_true]
      exact (h'.1.sub h.1).apply ⟨i,hi⟩ ⟨j,hj⟩
    · simp [hj]
  · simp [hi]

theorem scatter_change_formula (A : Finset I) (t : ℝ) (a : I → ℂ) (g g' : Matrix I I ℂ) :
    scatterChange A t a g g' =
    (2 * Complex.I * (t : ℂ)) •
      (sqrtDamping (imagDamping a) * cut A (g'-g) * sqrtDamping (imagDamping a)) := by
  ext i j
  simp only [scatterChange,cut,scattering,scatteringOfDamping,sqrtDamping,
    Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  split_ifs <;> ring

theorem projection_source (C : Matrix I B ℂ) : rangeProjection C * C = C := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [Matrix.toLpLin_mul]
  change Matrix.toEuclideanLin (rangeProjection C) (Matrix.toEuclideanLin C x) = _
  rw [SolS6.projection_apply]
  apply Submodule.starProjection_eq_self_iff.mpr
  exact ⟨x,rfl⟩

theorem cross_entry {s : TrialState B}
    (hA : ∀ i, i ∈ A ↔ i ∈ s.active ∧ i ∉ B)
    (hg : ∀ i j : s.active, s.hatG i j = trialInverse t a s i j)
    (i : I) (b : B) :
    trialCross t a s i b = if i ∈ A then
      (2 * Complex.I * (t:ℂ)) * ((Real.sqrt (a i).im:ℂ) * s.hatG i b *
        (Real.sqrt (a b).im:ℂ)) else 0 := by
  unfold trialCross
  by_cases hi : i ∈ s.active
  · by_cases hb : i ∈ B
    · simp [hA,hi,hb]
    · have hne : (⟨i,hi⟩ : s.active) ≠ ⟨b,s.core_active b.property⟩ :=
        fun he => hb ((show i = b.val from congrArg Subtype.val he).symm ▸ b.property)
      simp only [hA,hi,hb,not_false_eq_true,and_self,ite_true,ite_false,dite_true,
        scattering,scatteringOfDamping,sqrtDamping,imagDamping,Matrix.add_apply,
        Matrix.one_apply_ne hne,zero_add,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,
        Matrix.mul_diagonal,← hg]
  · simp [hA,hi]

set_option maxHeartbeats 850000 in
theorem scatter_supported {s : TrialState B} (ha : ∀ i, 0 < (a i).im)
    (hA : ∀ i, i ∈ A ↔ i ∈ s.active ∧ i ∉ B)
    (hg : ∀ i j : s.active, s.hatG i j = trialInverse t a s i j)
    (Y : Matrix B I ℂ)
    (hcol : ∀ j ∈ A, ∀ i ∈ A, g' i j - s.hatG i j = ∑ b : B, s.hatG i b * Y b j) :
    rangeProjection (trialCross t a s) * scatterChange A t a s.hatG g' =
      scatterChange A t a s.hatG g' := by
  let Z : Matrix B I ℂ := fun b j => if j ∈ A then
    Y b j * Real.sqrt (a j).im / Real.sqrt (a b).im else 0
  have he : scatterChange A t a s.hatG g' = trialCross t a s * Z := by
    ext i j
    rw [scatter_change_formula]
    simp only [Matrix.smul_apply,smul_eq_mul,sqrtDamping,Matrix.diagonal_mul,Matrix.mul_diagonal,
      imagDamping,cut,Matrix.sub_apply]
    rw [Matrix.mul_apply]
    by_cases hj : j ∈ A
    · by_cases hi : i ∈ A
      · rw [ite_eq_left ⟨hi,hj⟩,hcol j hj i hi,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha b)).ne'
        rw [cross_entry hA hg,ite_eq_left hi]
        simp only [Z,hj,ite_true]
        field_simp
      · simp [hi,cross_entry hA hg]
    · simp [hj,Z]
  rw [he,← Matrix.mul_assoc,projection_source]

end Anderson.Sweep.HeatChange
