module

public import General.SelectedLaw
public import General.Depth

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The last sweep uses a single residual, amplified by √2.
The two terms in its scale are equal at the last depth. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Seeds AndersonAC.S45

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p)

def last (g : ℝ) (k : ℕ) (u : Stream) := Real.sqrt 2 * W.reveal.clearing g k u

theorem last_input (g : ℝ) (k : ℕ) :
    CenteredAt k (W.last g k) (residual g k + residual g k) := by
  have hh := (W.reveal.clearing_input g k).scale (Real.sqrt 2)
  rw [last_sweep] at hh
  exact hh

theorem last_envelope {g : ℝ} (hg : 0 < g) (hs : g ≤ 1/2) (k : ℕ) (u : Stream) :
    |W.last g k u| ≤ loss W.C (residual g k + residual g k) *
      Real.sqrt (residual g k + residual g k) := by
  have h := W.reveal.clearing_bound W.pos hg hs (residual_pos hg k).le le_rfl u
  have h₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [last,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul h₂ h (abs_nonneg _) (by norm_num)).trans_eq ?_
  unfold loss Realization.allowance
  ring

theorem install_last (g : ℝ) (k : ℕ) (z : Input) (hz : z ∉ tagged p) :
    g * W.reveal.M k z.2.2 + Real.sqrt (1/2) * W.last g k z.2.2 = g * W.sample z := by
  have h : Real.sqrt (1/2) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  have hex : W.sample z = W.reveal.X z.2.2 := by simp [sample,hz]
  rw [last, ← mul_assoc, h, one_mul, hex]
  exact W.reveal.install_clearing g k z.2.2

theorem selected_last (Q : Measure α) [IsProbabilityMeasure Q] {i : ι}
    {g : ℝ} (hg : 0 < g) (hs : g ≤ 1/2) {m : ℕ} (hm : startDepth g ≤ m)
    {A : Set (Experiment α ι)} (hA : 0 < (W.random Q ι).real A)
    (ha : Before i (m - startDepth g) A) :
    MomentLaw (W.conditioned Q A) (2 * height g m) (loss W.C (2 * height g m))
      (fun ω => W.last g (m - startDepth g) (seeds i ω)) := by
  rw [height_eq hm, two_mul]
  exact W.selected_moments Q hA ha (W.last_input g _) (W.last_envelope hg hs _)

end Anderson.Split
