module

public import General.ConcreteContinuationBounds

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Completing the core after the last heat pivot. The cross-block
projection gives bounds independent of the actual core values. -/
noncomputable section
namespace Anderson.Sweep.HeatChange
open Matrix AndersonAC AndersonAC.S6
open scoped Matrix Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {t c : ℝ} {d : ℕ}

def coreConstant (c : ℝ) : ℝ := max (2/c) (2/c^2)

theorem coreConstant_nonneg (hc : 0 < c) : 0 ≤ coreConstant c :=
  (show 0 ≤ 2/c by positivity).trans (le_max_left _ _)

private theorem leverage_transfer {b a : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 < b)
    (hb' : 2/b ≤ coreConstant c) (ha : a ≤ e0) :
    2 * leverageScale t / (t * b) ≤ coreConstant c * t ^ a := by
  calc
    _ = 2/b * t ^ e0 := by
      rw [leverageScale,Real.rpow_add ht,Real.rpow_one]
      field_simp
    _ ≤ _ := mul_le_mul hb' (Real.rpow_le_rpow_of_exponent_ge ht ht' ha)
      (Real.rpow_nonneg ht.le _) ((by positivity : 0 ≤ 2/b).trans hb')

private theorem size_transfer {n : ℝ} (hc : 0 < c) (ht : 0 < t) (ht' : t ≤ 1)
    (hd : 1 ≤ d) (hs : n ≤ coreCap d t) :
    n / (t * c ^ 2) ≤ coreConstant c * t ^ (-1 - 0.47 * S78.delta) := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hν : nu d ≤ 0.47 * S78.delta := by
    refine (div_le_iff₀ (by linarith : 0 < (d:ℝ))).mpr ?_
    norm_num [S6.delta,S78.delta]
    linarith
  calc
    _ ≤ coreCap d t / (t*c^2) := div_le_div_of_nonneg_right hs (by positivity)
    _ = 1/c^2 * t ^ (-1 - nu d) := by
      rw [coreCap,sub_eq_add_neg,Real.rpow_add ht,Real.rpow_neg_one]
      field_simp
    _ ≤ _ := mul_le_mul
      ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (sq_nonneg c)).trans
        (le_max_right _ _))
      (Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith))
      (Real.rpow_nonneg ht.le _) (coreConstant_nonneg hc)

variable {B A : Finset I} {s : TrialState B} {a : I → ℂ} {g' : Matrix I I ℂ}

theorem core_bounds (hc : 0 < c) (ht : 0 < t) (ht' : t ≤ 1) (hd : 1 ≤ d)
    (hs : (B.card:ℝ) ≤ coreCap d t)
    (ha : ∀ i, c ≤ (a i).im) (hA : ∀ i, i ∈ A ↔ i ∈ s.active ∧ i ∉ B)
    (hg : ∀ i j : s.active, s.hatG i j = trialInverse t a s i j)
    (hr : Regular A t a g') (hp : projectionReady t a s)
    (Y : Matrix B I ℂ)
    (hcol : ∀ j ∈ A, ∀ i ∈ A, g' i j - s.hatG i j = ∑ b : B, s.hatG i b * Y b j) :
    Bounds (coreConstant c) t (scaledInverse t (cut A (g'-s.hatG))) := by
  have ha' (i) := hc.trans_le (ha i)
  have hr₀ : Regular A t a s.hatG :=
    (regular_trial ht ha' hg).compress id Function.injective_id A
      (fun i hi => ((hA i).mp hi).1)
  have hsup := scatter_supported ha' hA hg Y hcol
  obtain ⟨he,hrow,_,hF⟩ := SolS6.completionBounds_proof B I t c (leverageScale t)
    (imagDamping a) (trialCross t a s) (cut A (g'-s.hatG))
    (scatterChange A t a s.hatG g') ht hc (Real.rpow_nonneg ht.le _) ha
    (scatter_change_norm hr₀ hr) hsup (scatter_change_symm hr₀ hr)
    (scatter_change_formula A t a s.hatG g') hp
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [scaledInverse,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_comm (coreConstant c),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((he i j).trans
      (leverage_transfer ht ht' hc (le_max_left _ _) (by norm_num [e0,S6.delta,S78.delta])))
      (Real.sqrt_nonneg _)
  · intro i
    exact (hrow i).trans (leverage_transfer ht ht' (by positivity) (le_max_right _ _)
      (by norm_num [e0,S6.delta,S78.delta]))
  · rw [Fintype.card_coe] at hF
    exact hF.trans (size_transfer hc ht ht' hd hs)

end Anderson.Sweep.HeatChange
