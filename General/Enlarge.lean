module

public import General.PreInputs
public import General.Depth

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial data are monotone in the common upper constant. This lets
the geometric construction choose the monitoring dimension after
obtaining the Fourier constant. -/
noncomputable section
namespace Anderson.Sweep.Data
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {D : Data I}

theorem Initial.enlarge {C A : ℝ} {Λ V : Form I} (h : D.Initial C Λ V)
    (hc : 1 ≤ C) (ha : C ≤ A) : D.Initial A Λ V := by
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have h₁ (y : I → ℝ) : 0 ≤ power (l1 y) (4/3) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) _
  have h₂ (y : I → ℝ) : 0 ≤ power (l2sq y) (1/3) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have ht := mul_le_mul_of_nonneg_right ha D.ht.le
  refine ⟨?_,h.ready,h.contraction,h.kernel,?_,h.positive,?_,?_,?_⟩
  · intro i
    exact ⟨(h.broad i).1.trans ha,(one_div_le_one_div_of_le hc' ha).trans (h.broad i).2⟩
  · intro y hy
    exact (h.sharp y hy).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right ht (h.positive y hy)) _)
  · intro y hy
    exact (h.fourier y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (h₁ y)) (h₂ y))
  · intro y hy
    exact (h.dual y hy).trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (h₁ y)) (h₂ y)) _)
  · exact h.volume.trans (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg D.ht.le _))

end Anderson.Sweep.Data

namespace Anderson
theorem initial_short {u : ℝ} (hu : 0 < u) {g : ℝ} (hg : 0 < g) (hs : g < min 1 (u/2))
    {m : ℕ} (hm : startDepth g ≤ m) : initial g m < u := by
  have hh : height g m ≤ g^2 := by
    rw [height_eq hm,Scales.residual]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [lt_min_iff] at hs
  unfold initial
  nlinarith [hs.1,hs.2]

end Anderson
