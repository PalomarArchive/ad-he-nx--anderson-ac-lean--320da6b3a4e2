module

public import General.LimitLaw

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional expectations on the actual product probability space. -/
noncomputable section
namespace Anderson.Posterior.Walk
open MeasureTheory Set Pruning Seeds Filter Topology
open scoped ENNReal

variable {P : Law} {root : Cell} (s : Node P root 0) {C : ℝ} (hC : UniformDiameter P root C)

theorem conditional_on_states (n : ℕ) {f : Stream → ℝ} (hf : Integrable f streamLaw)
    (g : Node P root n → ℝ) (h : ∀ (r : Node P root n) (E : Set Stream),
      MeasurableSet[past n] E → (∀ u ∈ E, path s n u = r) →
      (∫ u in E, f u ∂streamLaw) = streamLaw.real E * g r) :
    streamLaw[f | past n] =ᵐ[streamLaw] fun u => g (path s n u) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (past_le n) hf
    (fun _ _ _ => (observable_int s n g).integrableOn) ?_
    (observable s n g).aestronglyMeasurable).symm
  intro A hA _
  symm
  refine by_state s n hf (observable_int s n g) ?_ A hA
  intro r E hm he
  have heq : EqOn (fun u => g (path s n u)) (fun _ => g r) E :=
    fun u hu => congrArg g (he u hu)
  rw [h r E hm he, setIntegral_congr_fun (past_le n _ hm) heq,setIntegral_const,smul_eq_mul]

theorem conditional_test (n : ℕ) (f : Node P root n → ℝ → ℝ)
    (hmf : ∀ r, Measurable (f r))
    (hf : Integrable (fun u => f (path s n u) (value s hC u)) streamLaw)
    (g : Node P root n → ℝ) (hg : ∀ r, (∫ x, f r x ∂r.law.μ) = g r) :
    streamLaw[fun u => f (path s n u) (value s hC u) | past n] =ᵐ[streamLaw]
      fun u => g (path s n u) := by
  refine conditional_on_states s n hf g ?_
  intro r E hm he
  have heq : EqOn (fun u => f (path s n u) (value s hC u))
      (fun u => f r (value s hC u)) E := by
    intro u hu
    exact congrArg (fun q => f q (value s hC u)) (he u hu)
  rw [setIntegral_congr_fun (past_le n _ hm) heq,
    ← integral_map (value_meas s hC).aemeasurable (hmf r).aestronglyMeasurable,
    conditional_map s hC r E hm he, integral_smul_measure, hg r,smul_eq_mul]
  rfl

theorem conditional_law (n : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    streamLaw[fun u => B.indicator (1 : ℝ → ℝ) (value s hC u) | past n] =ᵐ[streamLaw]
      fun u => (path s n u).law.μ.real B := by
  refine conditional_test s hC n (fun _ => B.indicator (1 : ℝ → ℝ))
    (fun _ => measurable_one.indicator hB) ?_ (fun r => r.law.μ.real B)
    (fun _ => integral_indicator_one hB)
  exact (preserves s hC).integrable_comp_of_integrable ((integrable_const (1 : ℝ)).indicator hB)

theorem conditional_mean (n : ℕ) :
    streamLaw[value s hC | past n] =ᵐ[streamLaw] M s n :=
  conditional_test s hC n (fun _ => id) (fun _ => measurable_id)
    ((preserves s hC).integrable_comp_of_integrable s.law.id_int)
    (fun r => r.law.mean) (fun _ => rfl)

theorem integrable_sq_of_bound {f : Stream → ℝ} {a : ℝ}
    (hm : Measurable f) (hb : ∀ u, |f u| ≤ a) :
    Integrable (fun u => (f u)^2) streamLaw := by
  refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (a^2) (ae_of_all _ ?_)
  intro u
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb u) _

theorem M_meas (n : ℕ) : Measurable (M s n) := (M_adapted s n).mono (past_le n) le_rfl

theorem residual_bound (n : ℕ) (u : Stream) : |value s hC u - M s n u| ≤ envelope C n :=
  (tail s hC n u).trans (hC _ _)

theorem conditional_variance (n : ℕ) :
    streamLaw[fun u => (value s hC u - M s n u)^2 | past n] =ᵐ[streamLaw]
      fun _ => target n :=
  conditional_test s hC n (fun r x => (x - r.law.mean)^2)
    (fun _ => (measurable_id.sub measurable_const).pow_const 2)
    (integrable_sq_of_bound ((value_meas s hC).sub (M_meas s n)) (residual_bound s hC n))
    (fun _ => target n) (fun r => r.var)

def D (n : ℕ) (u : Stream) := M s (n+1) u - M s n u

theorem increment_mean (n : ℕ) :
    streamLaw[D s n | past n] =ᵐ[streamLaw] fun _ => (0 : ℝ) := by
  have hi : Integrable (D s n) streamLaw := (M_int s _).sub (M_int s _)
  refine conditional_on_states s n hi (fun _ => 0) ?_
  intro r E hm he
  have h : ∀ u ∈ E, D s n u = (path s (n+1) u).law.mean - r.law.mean := by
    intro u hu
    rw [D,M,M,he u hu]
  rw [branch_integral s r E hm he hi (fun q => q.law.mean - r.law.mean) h,r.drift]

include hC in
theorem increment_second (n : ℕ) :
    streamLaw[fun u => (D s n u)^2 | past n] =ᵐ[streamLaw] fun _ => 3 * target n / 4 := by
  have hi : Integrable (fun u => (D s n u)^2) streamLaw :=
    integrable_sq_of_bound ((M_meas s (n+1)).sub (M_meas s n)) (jump s hC n)
  refine conditional_on_states s n hi (fun _ => 3 * target n / 4) ?_
  intro r E hm he
  have h : ∀ u ∈ E, (D s n u)^2 = ((path s (n+1) u).law.mean - r.law.mean)^2 := by
    intro u hu
    rw [D,M,M,he u hu]
  rw [branch_integral s r E hm he hi (fun q => (q.law.mean - r.law.mean)^2) h,r.second]

end Anderson.Posterior.Walk
