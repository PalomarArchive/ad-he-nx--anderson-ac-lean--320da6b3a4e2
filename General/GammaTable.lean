module

public import General.Deficit
public import AndersonAC.S45.JParts.Reindex

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A common input for each analytic family. The moment law may have
variance v below t, with a deficit of at most 4 t². All bounds below
use the same envelope G, linear in the input envelope L. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open Anderson.Sharp Anderson.LogLoss MeasureTheory S45
open scoped Matrix.Norms.L2Operator

variable {P Ω : Type} [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
variable {C A t L v : ℝ} {Λ W : Form P} {s : State P}

def envelope (C A : ℝ) := 60 * (2*C+A)^5 + 4 * (2*C+A) + A + 1

structure Inputs (C A t L v : ℝ) (s : State P) (Λ W : Form P) : Prop where
  constant : 1 ≤ C
  positive : 0 < A
  pre : Prestate t C Λ W s
  rows : AnalyticRows s t A
  size : 1 ≤ L
  small : Real.sqrt t * L < (4*(2*C+A)^2)⁻¹
  below : v ≤ t
  deficit : t-v ≤ 4*t^2
  diagonal : t < 1 / (2 * (A ^ 2 + 1))

namespace Inputs
variable (h : Inputs C A t L v s Λ W)
include h

theorem state_bound (x : P) : ‖s.g x x‖ + ‖s.r x‖ ≤ 2*C+A := by
  have hp : power t S45.beta ≤ 1 :=
    Real.rpow_le_one h.pre.scale.1.le h.pre.scale.2.le (by norm_num [S45.beta,S45.delta])
  have hz : ‖s.rawLag x‖ ≤ A := ((h.rows.1 x).1).trans
    (mul_le_of_le_one_right h.positive.le hp)
  have he : s.g x x = s.rawLag x + s.r x := (sub_add_cancel _ _).symm
  have hb := (h.pre.broad x).1
  calc
    _ ≤ (‖s.rawLag x‖ + ‖s.r x‖) + ‖s.r x‖ :=
      add_le_add ((congrArg norm he).le.trans (norm_add_le _ _)) le_rfl
    _ ≤ _ := by linarith

theorem major : 1 ≤ envelope C A ∧
    60 * (2*C+A)^5 * L + 4 * (2*C+A) + A ≤ envelope C A * L := by
  have hc := h.constant
  have ha := h.positive
  have hl := h.size
  unfold envelope
  constructor
  · exact le_add_of_nonneg_left (by positivity)
  · have hh := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 4*(2*C+A) + A + 1 by positivity)
    linarith

theorem pathwise (x : P) {z : ℝ} (hz : |z| ≤ L * Real.sqrt v) :
    1 + ((z : ℂ) + t * s.r x) * s.g x x ≠ 0 ∧
    ‖gamma t s x z‖ ≤ envelope C A * L := by
  have ht := h.pre.scale.1
  have hε := Real.sqrt_pos.mpr ht
  have hc : 1 ≤ 2*C+A := by linarith [h.constant,h.positive]
  have hl := h.size
  have hv : |z / Real.sqrt t| ≤ L := by
    rw [abs_div,abs_of_pos hε,div_le_iff₀ hε]
    exact hz.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.below)
      (zero_le_one.trans hl))
  have hb := pointwise s x hc hl ht hε (Real.sq_sqrt ht.le) h.small
    (mul_div_cancel₀ z hε.ne') hv (h.state_bound x)
  refine ⟨hb.1,hb.2.1.trans ?_⟩
  have he : 2*C+A ≤ (2*C+A)^5 := by
    simpa using pow_le_pow_right₀ hc (show 1 ≤ 5 by decide)
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hl)
  unfold envelope
  linarith [h.positive]

theorem statistics (μ : Measure Ω) [IsProbabilityMeasure μ] (x : P)
    (ξ : Ω → ℝ) (hξ : MomentLaw μ v L ξ) :
    GammaEstimate μ t (60*(2*C+A)^5*L + 4*(2*C+A)) s x ξ := by
  have ht := h.pre.scale.1
  have hc : 1 ≤ 2*C+A := by linarith [h.constant,h.positive]
  apply with_deficit (η := t-v) hc h.size ht h.pre.scale.2.le
    (sub_nonneg.mpr h.below) ((div_le_iff₀ ht).mpr (by nlinarith [h.deficit]))
    h.small μ s x ξ (h.state_bound x)
  refine ⟨hξ.measurable,hξ.mean,?_,hξ.bounded.mono ?_,?_⟩
  · rw [hξ.variance,sub_mul,one_mul,div_mul_cancel₀ _ ht.ne',sub_sub_cancel]
  · exact fun _ hh => hh.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt h.below) (zero_le_one.trans h.size))
  · exact sub_le_self _ (div_nonneg (sub_nonneg.mpr h.below) ht.le)

theorem mean (μ : Measure Ω) [IsProbabilityMeasure μ] (x : P)
    (ξ : Ω → ℝ) (hξ : MomentLaw μ v L ξ) :
    ‖∫ ω, gamma t s x (ξ ω) ∂μ‖ ≤
      envelope C A * L * Real.sqrt t * power t S45.beta := by
  have ht := h.pre.scale.1
  have hsqrt : Real.sqrt t ≤ power t S45.beta := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge ht h.pre.scale.2.le
      (by norm_num [S45.beta,S45.delta])
  have hond : 0 ≤ power t S45.beta := Real.rpow_nonneg ht.le _
  have hx : ‖s.z t x‖ ≤ A * Real.sqrt t * power t S45.beta := by
    simp only [State.z,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (h.rows.1 x).1 (Real.sqrt_nonneg _)).trans_eq (by ring)
  let K := 60 * (2*C+A)^5 * L + 4 * (2*C+A)
  have hc := h.constant
  have ha := h.positive
  have hl := h.size
  have hk : 0 ≤ K := by unfold K; positivity
  have he : K*t ≤ K * Real.sqrt t * power t S45.beta := by
    calc
      _ = K * Real.sqrt t * Real.sqrt t := by rw [mul_assoc,← sq,Real.sq_sqrt ht.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
  let z := ∫ ω, gamma t s x (ξ ω) ∂μ
  calc
    ‖z‖ ≤ ‖z + s.z t x‖ + ‖s.z t x‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (z+s.z t x) (s.z t x)
    _ ≤ K * Real.sqrt t * power t S45.beta + A * Real.sqrt t * power t S45.beta :=
      add_le_add ((h.statistics μ x ξ hξ).centered.trans he) hx
    _ ≤ _ := by
      rw [← add_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h.major.2 (Real.sqrt_nonneg _)) hond

end Inputs
end AndersonAC.AgentS45.Logarithmic
