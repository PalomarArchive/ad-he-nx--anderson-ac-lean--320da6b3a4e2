module

public import General.Conditional

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Lemma 2. The first n independent uniform variables, indexed
from 0 to n-1, generate the sigma-algebra `past n`. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Seeds Posterior
open scoped ENNReal

structure Realization (ρ : Law) (C : ℝ) where
  X : Stream → ℝ
  M : ℕ → Stream → ℝ
  posterior : ℕ → Stream → Measure ℝ
  sample : MeasurePreserving X streamLaw ρ.μ
  adapted : ∀ n, Measurable[past n] (M n)
  mean : ∀ n, streamLaw[X | past n] =ᵐ[streamLaw] M n
  zero : ∀ u, M 0 u = 0
  variance : ∀ n, streamLaw[fun u => (X u - M n u)^2 | past n] =ᵐ[streamLaw]
    fun _ => (1/4:ℝ)^n
  centered : ∀ n, streamLaw[fun u => M (n+1) u - M n u | past n] =ᵐ[streamLaw]
    fun _ => (0:ℝ)
  second : ∀ n, streamLaw[fun u => (M (n+1) u - M n u)^2 | past n] =ᵐ[streamLaw]
    fun _ => (3:ℝ) * (1/4:ℝ)^n / 4
  jump : ∀ n u, |M (n+1) u - M n u| ≤ C * ((n:ℝ)+1)^2 * (1/2:ℝ)^n
  tail : ∀ n u, |X u - M n u| ≤ C * ((n:ℝ)+1)^2 * (1/2:ℝ)^n
  probability : ∀ n u, IsProbabilityMeasure (posterior n u)
  finite : ∀ n, (range (posterior n)).Finite
  measurable : ∀ n (B : Set ℝ), Measurable[past n] (fun u => (posterior n u).real B)
  law : ∀ n (B : Set ℝ), MeasurableSet B →
    streamLaw[fun u => B.indicator (1 : ℝ → ℝ) (X u) | past n] =ᵐ[streamLaw]
      fun u => (posterior n u).real B

theorem lemmaTwo (P : Law) (hm : P.mean = 0) (hv : P.variance = 1)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ (ρ τ : Law) (C : ℝ),
      P.μ = ENNReal.ofReal (1-p) • ρ.μ + ENNReal.ofReal p • τ.μ ∧
      ρ.mean = 0 ∧ τ.mean = 0 ∧ ρ.variance = 1 ∧ τ.variance = 1 ∧
      0 < C ∧ Nonempty (Realization ρ C) := by
  obtain ⟨ρ,τ,root,C,s,hmix,hρ,hτ,vρ,vτ,hC,hs,hd⟩ := reveal_tree P hm hv p hp hp'
  refine ⟨ρ,τ,C,hmix,hρ,hτ,vρ,vτ,hC,⟨{
    X := Walk.value s hd
    M := Walk.M s
    posterior := fun n u => (Walk.path s n u).law.μ
    sample := by simpa only [hs] using Walk.preserves s hd
    adapted := Walk.M_adapted s
    mean := Walk.conditional_mean s hd
    zero := fun _ => (congrArg Law.mean hs).trans hρ
    variance := fun n => by simpa only [target_eq] using Walk.conditional_variance s hd n
    centered := Walk.increment_mean s
    second := fun n => by simpa only [target_eq, Walk.D] using Walk.increment_second s hd n
    jump := Walk.jump s hd
    tail := Walk.residual_bound s hd
    probability := fun _ _ => inferInstance
    finite := Walk.finite_laws s
    measurable := fun n B => Walk.observable s n (fun r => r.law.μ.real B)
    law := Walk.conditional_law s hd
  }⟩⟩

end Anderson
