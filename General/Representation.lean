module

public import General.Spectral

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Construct the scalar spectral measure using the Riesz–Markov–Kakutani
representation theorem on the compact real spectrum of a bounded
self-adjoint operator. -/
noncomputable section
namespace Anderson
open MeasureTheory CompactlySupported CompactlySupportedContinuousMap
open scoped InnerProductSpace

variable {d : ℕ} {T : Operator d}

local instance compactSpectrum (T : Operator d) : CompactSpace (spectrum ℝ T) :=
  (realCalculus d).compactSpace_spectrum T

def evalForm (hT : IsSelfAdjoint T) (u : State d) :
    C_c(↥(spectrum ℝ T), ℝ) →ₗ[ℝ] ℝ where
  toFun f := (⟪u, cfcHom hT f.toContinuousMap u⟫_ℂ).re
  map_add' f g := by
    change (⟪u, cfcHom hT (f.toContinuousMap + g.toContinuousMap) u⟫_ℂ).re = _
    rw [map_add, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re]
  map_smul' r f := by
    change (⟪u, cfcHom hT (r • f.toContinuousMap) u⟫_ℂ).re =
      r • (⟪u, cfcHom hT f.toContinuousMap u⟫_ℂ).re
    rw [map_smul, ContinuousLinearMap.smul_apply, ← algebraMap_smul ℂ r,
      inner_smul_right, show algebraMap ℝ ℂ r = (r : ℂ) from rfl, Complex.re_ofReal_mul,
      smul_eq_mul]

def positiveForm (hT : IsSelfAdjoint T) (u : State d) :
    C_c(↥(spectrum ℝ T), ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (evalForm hT u) (by
    intro f hf
    let k : C(↥(spectrum ℝ T), ℝ) := ⟨fun x => Real.sqrt (f x),
      Real.continuous_sqrt.comp f.continuous⟩
    have hk : f.toContinuousMap = k * k := by
      ext x
      exact (Real.mul_self_sqrt (show 0 ≤ f x from hf x)).symm
    let A := cfcHom hT k
    have hs : IsSelfAdjoint A := cfcHom_predicate hT k
    have he := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs
    change 0 ≤ (⟪u, cfcHom hT f.toContinuousMap u⟫_ℂ).re
    rw [hk, map_mul, ContinuousLinearMap.mul_apply]
    change 0 ≤ (⟪u, A (A u)⟫_ℂ).re
    rw [← show ⟪A u, A u⟫_ℂ = ⟪u, A (A u)⟫_ℂ from he u (A u)]
    exact le_of_le_of_eq (sq_nonneg ‖A u‖) (inner_self_eq_norm_sq (𝕜 := ℂ) (A u)).symm)

/-- Push forward from the real spectrum to the ambient energy line. -/
def scalarMeasure (hT : IsSelfAdjoint T) (u : State d) : Measure ℝ :=
  (RealRMK.rieszMeasure (positiveForm hT u)).map Subtype.val

theorem scalarMeasure_spec (hT : IsSelfAdjoint T) (u : State d) :
    Spectral T u (scalarMeasure hT u) := by
  intro f hf
  let F : C_c(↥(spectrum ℝ T), ℝ) :=
    ⟨⟨_, hf.continuousOn.restrict⟩, HasCompactSupport.of_compactSpace _⟩
  have hm := (measurable_subtype_coe (p := fun x => x ∈ spectrum ℝ T))
  unfold scalarMeasure
  constructor
  · rw [integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable]
    haveI : IsFiniteMeasureOnCompacts (RealRMK.rieszMeasure (positiveForm hT u)) := by
      unfold RealRMK.rieszMeasure
      infer_instance
    exact (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,
      cfc_apply f T hT hf.continuousOn]
    exact RealRMK.integral_rieszMeasure (positiveForm hT u) F

def siteMeasure (P : Law) (g : ℝ) (i : Site d) (ω : Config d) : Measure ℝ :=
  scalarMeasure (H_selfAdjoint P g ω) (delta i)

theorem siteMeasure_spec (P : Law) (g : ℝ) (i : Site d) (ω : Config d) :
    Spectral (H P g ω) (delta i) (siteMeasure P g i ω) :=
  scalarMeasure_spec _ _

end Anderson
