module

public import AndersonAC.S6.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The geometric fields of S6.TrialLocalInput, independent of the
choice of measure. Adapted from Yao Xu, AgentS78/Construction/
ClearingTrialH (Apache-2.0). -/
noncomputable section
namespace Anderson.Scheduling.CT
open AndersonAC.S6

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι]

structure TrialGeometry {core : Finset ι} {t : ℝ} {r : Ω → ι → ℂ}
    {g0 : Ω → Matrix ι ι ℂ} {order : ι ≃ Fin (Fintype.card ι)}
    (q : StoppedTrial (Ω := Ω) core t r g0 order)
    (d : ℕ) (c K Cloc : ℝ) (dist : ι → ι → ℝ) (collapsed : ℕ → Ω → ι → ι → ℝ)
    (ell : ℝ) : Prop where
  dist_nonneg : ∀ i j, 0 ≤ dist i j
  dist_symm : ∀ i j, dist i j = dist j i
  dist_triangle : ∀ i j k, dist i k ≤ dist i j + dist j k
  dist_self : ∀ i, dist i i = 0
  ell_lower : (1 / 256) * t ^ (-4 : ℤ) ≤ ell
  ell_upper : ell ≤ 2 * t ^ (-4 : ℤ)
  core_ball : ∃ center, ∀ b ∈ core, dist center b ≤ t ^ (-Cloc)
  shells : ∀ i (n : ℕ),
    ((Finset.univ.filter (fun j => (n : ℝ) ≤ dist i j ∧ dist i j < n + 1)).card : ℝ) ≤
      K * (1 + (n : ℝ)) ^ (d - 1)
  volume : ∀ i (L : ℝ), 0 ≤ L →
    ((Finset.univ.filter (fun j => dist i j ≤ L)).card : ℝ) ≤ K * (1 + L) ^ d
  metric : ∀ k ω, k ≤ q.stop ω →
    (∀ j < k, distanceToCore dist core (q.pivot j ω) < ell / 2) →
    ∀ i j, dist i j / 2 - t ^ (-(103 / 100 : ℝ)) ≤ collapsed k ω i j
  range_geometry : ∀ k ω, k ≤ q.stop ω →
    (∀ j < k, distanceToCore dist core (q.pivot j ω) < ell / 2) →
    ∃ H : Matrix ι ι ℂ,
      ExteriorGeometry d (fun i => max (distanceToCore (collapsed k ω) core i - 1) 0)
        H (trialCross t (r ω) (q.state k ω)) t (r ω)
  resolvent_decay : ∀ k ω, k < q.stop ω →
    (∀ j < k, distanceToCore dist core (q.pivot j ω) < ell / 2) →
    ∀ i j : {i // i ∈ (q.state k ω).active},
      ‖scaledInverse t (trialInverse t (r ω) (q.state k ω)) i j‖ ≤
        K / Real.sqrt t * Real.exp (-c * t * collapsed k ω i j)

end Anderson.Scheduling.CT
