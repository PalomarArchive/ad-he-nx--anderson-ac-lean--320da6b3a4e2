module

public import General.ExposureMoment

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The guard for the incremental estimates follows from the exposure
itself and the allowed positions of the clearing sweeps. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Seeds Sharp AndersonAC.S45 Set
open scoped ENNReal

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} {W : Split P p}

theorem early_variance {g : ℝ} (hg : 0 < g) (hs : g ≤ 1) {j m : ℕ}
    (hj : startDepth g ≤ j) (hm : 2*j ≤ m) :
    0 < Scales.residual g (j-startDepth g) ∧
    Scales.residual g (j-startDepth g) ≤ level g j m ∧
    level g j m - Scales.residual g (j-startDepth g) ≤ 4*(level g j m)^2 := by
  have he := (div_le_iff₀ (level_pos hg _ _)).mp (clearing_ratio hg hs hj hm)
  refine ⟨residual_pos hg _,le_add_of_nonneg_right (by unfold height; positivity),?_⟩
  rw [show level g j m - Scales.residual g (j-startDepth g) = height g m
    from add_sub_cancel_left _ _]
  exact he.trans_eq (by ring)

theorem Exposure.variance {A : Set (Experiment α ι)} {ξ : Experiment α ι → ℝ}
    {g v : ℝ} {j m : ℕ} (h : W.Exposure g m A ξ j v)
    (hg : 0 < g) (hs : g ≤ 1) (hj : startDepth g ≤ j) (hm : 2*startDepth g ≤ m) :
    0 < v ∧ v ≤ level g j m ∧ level g j m - v ≤ 4*(level g j m)^2 := by
  have hp := level_pos hg j m
  have hv : level g j m - level g j m ≤ 4*(level g j m)^2 := by
    rw [sub_self]
    positivity
  cases h with
  | tagged i ha e =>
    simpa only [Nat.sub_self, Scales.residual, pow_zero, mul_one] using
      early_variance hg hs (le_refl (startDepth g)) hm
  | ordinary i j ha e => exact ⟨hp,le_rfl,hv⟩
  | clearing i j hj' ha e => exact early_variance hg hs hj hj'
  | last i ha e =>
    rw [show 2*height g j = level g j j by rw [level, ← height_eq hj,two_mul]]
    exact ⟨hp,le_rfl,hv⟩

end Anderson.Split
