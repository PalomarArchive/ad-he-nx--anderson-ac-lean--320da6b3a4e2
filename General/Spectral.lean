module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import General.Model

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scalar spectral measures and the last implication in Section 6.
Continuous test functions specify the spectral measure via mathlib's real
continuous functional calculus. No Borel projection operator is postulated. -/

noncomputable section
namespace Anderson
/-- Fix the real functional calculus on this particular operator algebra.
This also fixes the scalar tower used by subsequent formulas. -/
noncomputable instance realCalculus (d : ℕ) :
    ContinuousFunctionalCalculus ℝ (Operator d) IsSelfAdjoint :=
  (IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := Operator d)).toContinuousFunctionalCalculus
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {T : Operator d} {u : State d} {ν : Measure ℝ}

/-- The test at the constant function 1 gives finiteness and total mass ‖u‖². -/
def Spectral (T : Operator d) (u : State d) (ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f →
    Integrable f ν ∧ (∫ t, f t ∂ν) = (⟪u, cfc f T u⟫_ℂ).re

def HasAC (T : Operator d) : Prop :=
  IsSelfAdjoint T ∧ ∃ u : State d, u ≠ 0 ∧
    ∃ ν : Measure ℝ, Spectral T u ν ∧ ν ≪ volume

/-- For a fixed law the exceptional set may depend on the coupling. -/
def TUP0035 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ g : ℝ, 0 < g → g < g₀ → ∀ᵐ ω ∂P.iid d, HasAC (H P g ω)

theorem Spectral.finite (h : Spectral T u ν) : IsFiniteMeasure ν :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    (h _ continuous_const).1

def weight (f : ℝ → ℝ) (x : ℝ) := ENNReal.ofReal (f x ^ 2)

theorem weight_measurable {f : ℝ → ℝ} (hf : Continuous f) : Measurable (weight f) :=
  (hf.pow 2).measurable.ennreal_ofReal

/-- The spectral measure of f(T)u is f² times that of u. -/
theorem Spectral.apply_cfc (h : Spectral T u ν) {f : ℝ → ℝ} (hf : Continuous f) :
    Spectral T (cfc f T u) (ν.withDensity (weight f)) := by
  intro g hg
  have hw := weight_measurable hf
  have ht : ∀ᵐ x ∂ν, weight f x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (weight f x).toReal • g x) = fun x => f x * (g x * f x) := by
    funext x
    rw [weight, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    ring
  obtain ⟨hi, hint⟩ := h (fun x => f x * (g x * f x)) (hf.mul (hg.mul hf))
  rw [integrable_withDensity_iff_integrable_smul' hw ht,
    integral_withDensity_eq_integral_toReal_smul hw ht, he]
  refine ⟨hi, ?_⟩
  have hs : IsSelfAdjoint (cfc f T) := IsSelfAdjoint.cfc
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs
  rw [hint, cfc_mul f (fun x => g x * f x) T hf.continuousOn (hg.mul hf).continuousOn,
    cfc_mul g f T hg.continuousOn hf.continuousOn, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply]
  exact congrArg Complex.re (hsym u (cfc g T (cfc f T u))).symm

/-- A continuous cutoff, positive exactly on the given open interval. -/
def tent (a b x : ℝ) := max 0 (min (x - a) (b - x))

theorem tent_continuous (a b : ℝ) : Continuous (tent a b) :=
  continuous_const.max ((continuous_id.sub continuous_const).min
    (continuous_const.sub continuous_id))

theorem tent_pos_iff {a b x : ℝ} : 0 < tent a b x ↔ x ∈ Ioo a b := by
  simp [tent]

theorem tent_weight_ac {a b : ℝ} (hac : ν.restrict (Ioo a b) ≪ volume) :
    ν.withDensity (weight (tent a b)) ≪ volume := by
  have he : (Ioo a b).indicator (weight (tent a b)) = weight (tent a b) := by
    funext x
    by_cases hx : x ∈ Ioo a b
    · exact indicator_of_mem hx _
    · have hz : tent a b x = 0 :=
        le_antisymm (le_of_not_gt (mt tent_pos_iff.mp hx)) (le_max_left _ _)
      simp [indicator_of_notMem hx, weight, hz]
  rw [← he, withDensity_indicator measurableSet_Ioo]
  exact (withDensity_absolutelyContinuous _ _).trans hac

/-- A single nonzero absolutely continuous restriction is enough. We construct
the witness vector explicitly, even if the remaining spectrum is singular. -/
theorem hasAC_of_interval (hT : IsSelfAdjoint T) (hν : Spectral T u ν)
    {a b : ℝ} (hmass : 0 < ν (Ioo a b)) (hac : ν.restrict (Ioo a b) ≪ volume) :
    HasAC T := by
  have hf := tent_continuous a b
  refine ⟨hT, cfc (tent a b) T u, ?_, _, hν.apply_cfc hf, tent_weight_ac hac⟩
  have hp : 0 < ∫ t, tent a b t ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => le_max_left _ _) (hν _ hf).1).mpr
    exact hmass.trans_le (measure_mono fun x hx => (tent_pos_iff.mpr hx).ne')
  intro hz
  rw [(hν _ hf).2, hz, inner_zero_right, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- Only the origin measure is required for the weaker spreadsheet conclusion. -/
def OriginBand (T : Operator d) (a b : ℝ) : Prop :=
  ∃ ν : Measure ℝ, Spectral T (delta 0) ν ∧
    0 < ν (Ioo a b) ∧ ν.restrict (Ioo a b) ≪ volume

theorem OriginBand.hasAC {a b : ℝ} (h : OriginBand T a b) (hT : IsSelfAdjoint T) :
    HasAC T := by
  obtain ⟨_, hν, hm, ha⟩ := h
  exact hasAC_of_interval hT hν hm ha

end Anderson
