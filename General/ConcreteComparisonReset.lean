module

public import General.ConcreteComparisonNumerics
public import AndersonAC.S78.DiagonalReset
public import AndersonAC.S78Var.Proof
public import AndersonAC.S2.WardPackage

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A diagonal reset on a physical Schur complement. Constants and the
smallness threshold are chosen before the active set and the matrix. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open AndersonAC AndersonAC.S45 Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

structure Eligible (M : CMat I) (s : S45.State I) (A t : ℝ) : Prop where
  real : ∀ i j, M i j = M j i ∧ (M i j).im = 0
  inverse : s.g = S78.resetInverse M s.r t
  broad : ∀ i, ‖s.r i‖ ≤ A ∧ 1 / A ≤ s.p i
  diagonal : ∀ i, ‖s.g i i - s.r i‖ ≤ 10 * A^3 * power t beta
  kernel : ‖s.K t‖ ≤ 1 / 5
  rows : ∀ i, s.fourthRow t Finset.univ i ≤ (1 / 2) * rowCap t
  resolvent : rowNorm (s.P t) ≤ 4 * A * logFactor t

def updated (M : CMat I) (r : I → ℂ) (t : ℝ) : S45.State I :=
  ⟨S78.resetInverse M r t, r⟩

structure Corrected (M : CMat I) (s : S45.State I) (ζ : I → ℂ) (A B t : ℝ) : Prop where
  size : ‖ζ‖ ≤ t ^ (0.35 * S78.delta)
  variation : S78.ResetOutput M s.r ζ t B
  broad : ∀ i, ‖(s.r + ζ) i‖ ≤ 2 * A ∧ 1 / (2 * A) ≤ ((s.r + ζ) i).im
  kernel : ‖(updated M (s.r + ζ) t).K t‖ ≤ 1 / 3

variable {M : CMat I} {s : S45.State I} {A B t : ℝ}

theorem Eligible.diag_bound (hA : 1 ≤ A) (ht : Small A B t) (h : Eligible M s A t) (i : I) :
    (S78.resetInverse M s.r t i i).im ≤ 8 * A := by
  rw [← h.inverse]
  have h₁ := (h.diagonal i).trans (ht.lag.trans ht.norm)
  have h₂ : ‖s.g i i‖ ≤ ‖s.g i i - s.r i‖ + ‖s.r i‖ := norm_le_norm_sub_add _ _
  exact (Complex.im_le_norm _).trans (by linarith [(h.broad i).1])

theorem Eligible.lag_bound (ht : Small A B t) (h : Eligible M s A t) :
    ‖S78.resetLag M s.r t‖ ≤ t ^ (0.36 * S78.delta) := by
  refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg ht.positive.le _)).mpr fun i => ?_
  rw [S78.resetLag, ← h.inverse]
  exact (h.diagonal i).trans ht.lag

theorem Eligible.kernel_bound (h : Eligible M s A t) :
    S78.matrixNorm (S78.squareKernel ((Real.sqrt t : ℂ) • S78.resetInverse M s.r t)) < 1 / 2 := by
  rw [norm_eq, ← h.inverse]
  exact h.kernel.trans_lt (by norm_num)

theorem Eligible.row_bound (hA : 1 ≤ A) (ht : Small A B t) (h : Eligible M s A t)
    (v : I → ℂ) :
    ‖(1 - S78.squareKernel ((Real.sqrt t : ℂ) • S78.resetInverse M s.r t))⁻¹ *ᵥ v‖ ≤
      8 * A * Real.log (1 / t) * ‖v‖ := by
  rw [← h.inverse]
  exact row_operator hA ht h.resolvent v

theorem Eligible.kernel_after {ζ : I → ℂ} (ht : Small A B t) (h : Eligible M s A t)
    (hB : 0 < B) (hζ : ‖ζ‖ ≤ t ^ (0.35 * S78.delta)) (hv : S78.ResetOutput M s.r ζ t B) :
    ‖(updated M (s.r + ζ) t).K t‖ ≤ 1 / 3 := by
  have hh := hv.2.2.2.2.1
  rw [norm_eq, ← h.inverse] at hh
  have hdiff : ‖(updated M (s.r + ζ) t).K t - s.K t‖ ≤ 1 / 10 :=
    hh.trans ((mul_le_mul_of_nonneg_left hζ hB.le).trans ht.variation)
  refine (norm_le_norm_sub_add _ (s.K t)).trans ?_
  exact (add_le_add hdiff h.kernel).trans (by norm_num)

theorem correction {A : ℝ} (hA : 1 ≤ A) :
    ∃ B t₀ : ℝ, 0 < B ∧ 0 < t₀ ∧
    ∀ t, 0 < t → t < t₀ → Small A B t ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (M : CMat I) (s : S45.State I), Eligible M s A t →
        ∃ ζ, Corrected M s ζ A B t := by
  have hp := zero_lt_one.trans_le hA
  obtain ⟨B, u, hB, hu, H⟩ := SolS78.diagonal_reset_of_variation
    Blueprint.Packages.ward SolS78.reset_variation_proof (1 / A) (8 * A)
      (by positivity) (by linarith)
  obtain ⟨v, hv, hsmall⟩ := small A B
  refine ⟨B, min u v, hB, lt_min hu hv, ?_⟩
  intro t ht hs
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp hs
  have h := hsmall t ht ht₂
  refine ⟨h, ?_⟩
  intro I _ _ _ M s hM
  have hr (i : I) : 1 / A ≤ (s.r i).im ∧ (s.r i).im ≤ 8 * A ∧ ‖s.r i‖ ≤ 8 * A := by
    have hu' : ‖s.r i‖ ≤ 8 * A := (hM.broad i).1.trans (by linarith)
    exact ⟨(hM.broad i).2, (Complex.im_le_norm _).trans hu', hu'⟩
  obtain ⟨ζ, hζ, ho, hd⟩ := H I M s.r t ht ht₁ hM.real hr
    (hM.diag_bound hA h) hM.kernel_bound (hM.row_bound hA h) (hM.lag_bound h)
  refine ⟨ζ, hζ, ho, fun i => ?_, hM.kernel_after h hB hζ ho⟩
  refine ⟨(norm_add_le _ _).trans ?_, ?_⟩
  · have hb := (norm_le_pi_norm ζ i).trans (hζ.trans h.radius)
    linarith [(hM.broad i).1]
  · rw [show 1 / (2 * A) = 1 / A / 2 by ring]
    exact (hd i).1

end Anderson.Scheduling.Recenter

