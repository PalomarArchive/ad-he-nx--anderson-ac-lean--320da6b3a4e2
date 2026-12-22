module

public import General.SelectedLaw
public import General.LogLoss
public import AndersonAC.S45.GammaProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A logarithmic-loss version of the scalar resolvent estimate.
The explicit witnesses in the moment proof cost at most ten powers of
the logarithm. This suffices for arbitrary fixed positive slack. -/
noncomputable section
namespace Anderson.LogLoss
open AndersonAC.S45 AndersonAC.AgentS45 MeasureTheory Filter Topology

def scaleBound (C t : ℝ) := C * logFactor t ^ 2
def errorFactor (C t : ℝ) := (100 * C^5) * logFactor t ^ 10

variable {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

structure GammaEstimate (μ : Measure Ω) (t L : ℝ) (s : AndersonAC.S45.State I) (x : I)
    (ξ : Ω → ℝ) : Prop where
  pointwise : ∀ᵐ ω ∂μ, ‖gamma t s x (ξ ω)‖ ≤ L ∧
    1 + ((ξ ω : ℂ) + t * s.r x) * s.g x x ≠ 0
  centered : ‖(∫ ω, gamma t s x (ξ ω) ∂μ) + s.z t x‖ ≤ L * t
  second : ‖(∫ ω, gamma t s x (ξ ω) ^ 2 ∂μ) - 1‖ ≤ L * Real.sqrt t
  norm_second : |(∫ ω, ‖gamma t s x (ξ ω)‖ ^ 2 ∂μ) - 1| ≤ L * Real.sqrt t

def GoodScale (C t : ℝ) : Prop :=
  0 < t ∧ 1 ≤ logFactor t ∧ 1 ≤ scaleBound C t ∧ t < (4 * (scaleBound C t)^2)⁻¹ ^ 2

theorem good_small {C : ℝ} (hC : 1 ≤ C) : ∀ᶠ t : ℝ in 𝓝[>] 0, GoodScale C t := by
  filter_upwards [self_mem_nhdsWithin,bound_eventually,moment_threshold hC] with t ht hb hm
  exact ⟨ht,hb.1,hm⟩

theorem factor_small (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => errorFactor C t * t^a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  absorb _ _ ha

theorem gamma_logarithmic {C t : ℝ} (hC : 1 ≤ C) (ht : GoodScale C t)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : AndersonAC.S45.State I) (x : I) (ξ : Ω → ℝ)
    (hstate : ‖s.g x x‖ + ‖s.r x‖ ≤ C) (hM : MomentLaw μ t (scaleBound C t) ξ) :
    GammaEstimate μ t (errorFactor C t) s x ξ := by
  obtain ⟨ht,hl,hb,hs⟩ := ht
  have hc : C ≤ scaleBound C t :=
    le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ hl)
  have he : errorFactor C t = 100 * (scaleBound C t)^5 := by
    unfold errorFactor scaleBound
    ring
  rw [he]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := gamma_moments_explicit _ hb I Ω μ t s x ξ ht hs (hstate.trans hc) hM
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem error_spend (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, errorFactor C t * t ≤ t^((1:ℝ)-a) ∧
      errorFactor C t * Real.sqrt t ≤ t^((1/2:ℝ)-a) := by
  filter_upwards [spend (100*C^5) 10 (show (1:ℝ)-a < 1 by linarith),
    spend (100*C^5) 10 (show (1/2:ℝ)-a < 1/2 by linarith)] with t h₁ h₂
  rw [Real.rpow_one] at h₁
  rw [Real.sqrt_eq_rpow]
  exact ⟨h₁,h₂⟩

end Anderson.LogLoss

namespace Anderson.Split
open AndersonAC.S45 MeasureTheory LogLoss

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem selected_gamma {i : ι} {k : ℕ} {A : Set (Experiment α ι)}
    (hA : 0 < (W.random Q ι).real A) (ha : Before i k A)
    {g η : ℝ} (hg : 0 < g) (hs : g ≤ 1/2) (hη : 0 ≤ η) (hle : η ≤ Scales.residual g k)
    {I : Type} [Fintype I] [DecidableEq I] (s : AndersonAC.S45.State I) (x : I)
    {C : ℝ} (hC : 1 ≤ C) (hCW : 2*W.C ≤ C)
    (hstate : ‖s.g x x‖ + ‖s.r x‖ ≤ C)
    (ht : GoodScale C (Scales.residual g k + η)) :
    GammaEstimate (W.conditioned Q A) (Scales.residual g k + η)
      (errorFactor C (Scales.residual g k + η)) s x
      (fun ω => W.reveal.ordinary g η k (seeds i ω)) := by
  have : IsProbabilityMeasure (W.conditioned Q A) := W.conditioned_prob Q hA
  have h := W.selected_ordinary Q hA ha hg hs hη hle
  apply gamma_logarithmic hC ht _ _ _ _ hstate
  refine ⟨h.measurable,h.mean,h.variance,?_⟩
  apply h.bounded.mono
  intro ω hω
  refine hω.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  unfold loss scaleBound logFactor
  rw [one_div]
  exact mul_le_mul_of_nonneg_right hCW (sq_nonneg _)

end Anderson.Split
