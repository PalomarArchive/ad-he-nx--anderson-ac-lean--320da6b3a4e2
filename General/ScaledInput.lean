module

public import General.LemmaTwo
public import General.Scales

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Exact conditional moments for ordinary and clearing queries.
The index k counts completed ordinary reveals at the site. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Seeds Scales
open scoped ENNReal

structure CenteredAt (k : ℕ) (f : Stream → ℝ) (v : ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable f streamLaw
  square : Integrable (fun u => (f u)^2) streamLaw
  mean : streamLaw[f | past k] =ᵐ[streamLaw] fun _ => (0:ℝ)
  variance : streamLaw[fun u => (f u)^2 | past k] =ᵐ[streamLaw] fun _ => v

theorem CenteredAt.scale {k : ℕ} {f : Stream → ℝ} {v : ℝ} (h : CenteredAt k f v) (a : ℝ) :
    CenteredAt k (fun u => a * f u) (a^2 * v) := by
  have he : (fun u => (a * f u)^2) = a^2 • (fun u => (f u)^2) := by
    funext u
    exact mul_pow _ _ _
  refine ⟨measurable_const.mul h.measurable,h.integrable.const_mul _,?_,?_,?_⟩
  · rw [he]
    exact h.square.const_mul _
  · refine (condExp_smul (μ := streamLaw) a f (past k)).trans ?_
    filter_upwards [h.mean] with u hu
    exact (congrArg (fun x => a * x) hu).trans (mul_zero a)
  · rw [he]
    refine (condExp_smul (μ := streamLaw) (a^2) (fun u => (f u)^2) (past k)).trans ?_
    filter_upwards [h.variance] with u hu
    exact congrArg (fun x => a^2 * x) hu

namespace Realization
variable {ρ : Law} {C : ℝ} (W : Realization ρ C)

theorem M_meas (k : ℕ) : Measurable (W.M k) := (W.adapted k).mono (past_le k) le_rfl

theorem M_integrable (k : ℕ) : Integrable (W.M k) streamLaw :=
  integrable_condExp.congr (W.mean k)

theorem X_integrable : Integrable W.X streamLaw :=
  W.sample.integrable_comp_of_integrable ρ.id_int

def step (k : ℕ) (u : Stream) := W.M (k+1) u - W.M k u
def rest (k : ℕ) (u : Stream) := W.X u - W.M k u

theorem step_input (k : ℕ) : CenteredAt k (W.step k) (3 * (1/4:ℝ)^k / 4) := by
  have hm : Measurable (W.step k) := (W.M_meas _).sub (W.M_meas _)
  exact ⟨hm,(W.M_integrable _).sub (W.M_integrable _),
    Posterior.Walk.integrable_sq_of_bound hm (W.jump k),W.centered k,W.second k⟩

theorem rest_input (k : ℕ) : CenteredAt k (W.rest k) ((1/4:ℝ)^k) := by
  have hm : Measurable (W.rest k) := W.sample.measurable.sub (W.M_meas _)
  refine ⟨hm,W.X_integrable.sub (W.M_integrable k),
    Posterior.Walk.integrable_sq_of_bound hm (W.tail k),?_,W.variance k⟩
  refine (condExp_sub W.X_integrable (W.M_integrable k) (past k)).trans ?_
  rw [condExp_of_stronglyMeasurable (past_le k) (W.adapted k).stronglyMeasurable (W.M_integrable k)]
  filter_upwards [W.mean k] with u hu
  exact sub_eq_zero.mpr hu

def weight (g η : ℝ) (k : ℕ) := 1 - ratio (residual g k) η

theorem weight_bounds {g η : ℝ} (hg : 0 < g) (k : ℕ) (hη : 0 ≤ η)
    (hle : η ≤ residual g k) : 3/8 ≤ weight g η k ∧ weight g η k ≤ 3/4 := by
  obtain ⟨hl,hu⟩ := ratio_bounds (residual_pos hg k) hη hle
  unfold weight
  constructor <;> linarith

def ordinary (g η : ℝ) (k : ℕ) (u : Stream) := (g / Real.sqrt (weight g η k)) * W.step k u
def clearing (g : ℝ) (k : ℕ) (u : Stream) := g * W.rest k u

theorem ordinary_input {g η : ℝ} (hg : 0 < g) (k : ℕ) (hη : 0 ≤ η)
    (hle : η ≤ residual g k) :
    CenteredAt k (W.ordinary g η k) (residual g k + η) := by
  obtain ⟨hw,he⟩ := ordinary_variance (residual_pos hg k) hη hle
  have hs : (g / Real.sqrt (weight g η k))^2 * (3 * (1/4:ℝ)^k / 4) = residual g k + η := by
    unfold weight
    rw [div_pow, Real.sq_sqrt hw.le, ← he]
    rw [div_mul_eq_mul_div]
    congr 1
    unfold Scales.residual
    ring
  exact hs ▸ (W.step_input k).scale (g / Real.sqrt (weight g η k))

theorem clearing_input (g : ℝ) (k : ℕ) :
    CenteredAt k (W.clearing g k) (residual g k) := (W.rest_input k).scale g

theorem install_ordinary {g η : ℝ} (hg : 0 < g) (k : ℕ) (hη : 0 ≤ η)
    (hle : η ≤ residual g k) (u : Stream) :
    g * W.M k u + Real.sqrt (weight g η k) * W.ordinary g η k u = g * W.M (k+1) u := by
  have hw : 0 < weight g η k := (ordinary_variance (residual_pos hg k) hη hle).1
  unfold ordinary step
  rw [← mul_assoc (Real.sqrt _), mul_div_cancel₀ _ (Real.sqrt_pos.mpr hw).ne']
  ring

theorem install_clearing (g : ℝ) (k : ℕ) (u : Stream) :
    g * W.M k u + W.clearing g k u = g * W.X u := by unfold clearing rest; ring

end Realization
end Anderson
