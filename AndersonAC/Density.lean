module

public import OAI.MathematicalPhysics.Anderson.Certificates

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Arbitrary single-site distributions on the compact reference interval.
The bound D compares one site with the reference probability measure.
We never compare the infinite iid product with the uniform product.
-/
noncomputable section
namespace OAI.Anderson
open MeasureTheory
open scoped ENNReal

class SiteLaw where
  μ : Measure SingleSite
  probability : IsProbabilityMeasure μ
  D : ℝ
  pos : 0 < D
  domination : μ ≤ ENNReal.ofReal D • uniformSite

@[instance_reducible] def referenceLaw : SiteLaw where
  μ := uniformSite
  probability := inferInstance
  D := 1
  pos := one_pos
  domination := by simp

variable [siteLaw : SiteLaw]

def boxSite : Measure SingleSite := siteLaw.μ

instance boxSite_probability : IsProbabilityMeasure boxSite := siteLaw.probability

theorem boxSite_ac : boxSite ≪ uniformSite := by
  intro s hs
  refine le_zero_iff.mp (siteLaw.domination s |>.trans ?_)
  rw [Measure.smul_apply, smul_eq_mul, hs, mul_zero]

theorem boxSite_val_null (s : Set ℝ) (hs : MeasurableSet s) (h : volume s = 0) :
    boxSite ((fun x : SingleSite => (x : ℝ)) ⁻¹' s) = 0 := by
  apply boxSite_ac
  rw [← Measure.map_apply measurable_subtype_coe hs, uniformSite_map_val,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, measure_mono_null Set.inter_subset_left h, mul_zero]

instance boxSite_noAtoms : NullSingletonClass boxSite where
  measure_singleton := by
    intro x
    have h : (fun y : SingleSite => (y : ℝ)) ⁻¹' {(x : ℝ)} = {x} := by
      ext y
      exact Subtype.val_injective.eq_iff
    rw [← h]
    exact boxSite_val_null _ (measurableSet_singleton _) (measure_singleton _)

def boxLaw (d : ℕ) : Measure (Configuration d) :=
  Measure.infinitePi (fun _ : Site d => boxSite)

instance boxLaw_probability (d : ℕ) : IsProbabilityMeasure (boxLaw d) := by
  unfold boxLaw
  infer_instance

def boxTorusLaw (d m : ℕ) : Measure (TorusConfiguration d m) :=
  Measure.pi (fun _ : Torus d m => boxSite)

instance boxTorusLaw_probability (d m : ℕ) : IsProbabilityMeasure (boxTorusLaw d m) := by
  unfold boxTorusLaw
  infer_instance

/-- Used solely in the scalar averaging bounds. The matrix coupling stays g. -/
def averagingScale (g : ℝ) : ℝ := g / siteLaw.D

theorem averagingScale_pos {g : ℝ} (hg : 0 < g) : 0 < averagingScale g :=
  div_pos hg siteLaw.pos

theorem boxSite_integral_le (f : SingleSite → ℝ) (hf : Continuous f) (hn : ∀ s, 0 ≤ f s) :
    (∫ s, f s ∂boxSite) ≤ siteLaw.D * ∫ s, f s ∂uniformSite := by
  have : IsFiniteMeasure (ENNReal.ofReal siteLaw.D • uniformSite) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hi : Integrable f (ENNReal.ofReal siteLaw.D • uniformSite) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := integral_mono_measure siteLaw.domination (ae_of_all _ hn) hi
  rwa [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal siteLaw.pos.le] at he

end OAI.Anderson
