module

public import General.Transition

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Identification of the limit on every past event by continuous test functions. -/
noncomputable section
namespace Anderson.Posterior.Walk
open MeasureTheory Set Pruning Seeds Filter Topology
open scoped ENNReal

variable {P : Law} {root : Cell} (s : Node P root 0) {C : ℝ} (hC : UniformDiameter P root C)

theorem test_bound (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ B, ∀ n u, ‖test s f n u‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := f) (s := Icc s.cell.lo s.cell.hi) hf.continuousOn
  refine ⟨B,fun n u => ?_⟩
  have ha : ∀ᵐ x ∂(path s n u).law.μ, x ∈ s.cell.region := in_earlier s u (Nat.zero_le _)
  have h := norm_integral_le_of_norm_le_const
    (μ := (path s n u).law.μ) (f := f) (C := B) (ha.mono fun x hx => hB x ⟨hx.1.le,hx.2⟩)
  simpa only [test, probReal_univ, mul_one] using h

theorem limit_near (n : ℕ) (u : Stream) :
    ∀ᵐ x ∂(path s n u).law.μ, dist x (value s hC u) ≤ 2 * envelope C n := by
  filter_upwards [(path s n u).tail] with x hx
  rw [Real.dist_eq]
  have h : |x - M s n u| ≤ (path s n u).cell.width := hx
  have ht := tail s hC n u
  rw [abs_sub_comm] at ht
  exact (abs_sub_le x (M s n u) (value s hC u)).trans
    ((add_le_add (h.trans (hC _ _)) (ht.trans (hC _ _))).trans_eq (two_mul _).symm)

theorem test_tends (f : ℝ → ℝ) (hf : Continuous f) (u : Stream) :
    Tendsto (fun n => test s f n u) atTop (𝓝 (f (value s hC u))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := value s hC u))
    (ε/2) (half_pos hε)
  have hz : Tendsto (fun n => 2 * envelope C n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (envelope_limit C).const_mul 2
  filter_upwards [hz.eventually (gt_mem_nhds hδ)] with n hn
  let V := f (value s hC u)
  have hu : ∀ᵐ x ∂(path s n u).law.μ, ‖f x - V‖ ≤ ε/2 := by
    filter_upwards [limit_near s hC n u] with x hx
    rw [← dist_eq_norm]
    exact (hd (hx.trans_lt hn)).le
  have hb := norm_integral_le_of_norm_le_const
    (f := fun x => f x - V) (μ := (path s n u).law.μ) (C := ε/2) hu
  rw [integral_sub ((path s n u).law.continuous_int hf) (integrable_const V),
    integral_const, probReal_univ, one_smul,mul_one] at hb
  rw [dist_eq_norm]
  exact hb.trans_lt (half_lt_self hε)

theorem test_identity (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ)
    (A : Set Stream) (hA : MeasurableSet[past n] A) :
    (∫ u in A, f (value s hC u) ∂streamLaw) = ∫ u in A, test s f n u ∂streamLaw := by
  obtain ⟨B,hB⟩ := test_bound s f hf
  have h := tendsto_integral_of_dominated_convergence (μ := streamLaw.restrict A)
    (F := test s f) (f := fun u => f (value s hC u)) (fun _ => B)
    (fun k => (test_int s f k).integrableOn.aestronglyMeasurable)
    (integrable_const B) (fun k => ae_of_all _ (hB k)) (ae_of_all _ (test_tends s hC f hf))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (test_martingale s f hf hk A hA).symm

/-- On a past event with current posterior r, the pushforward of restricted
seed measure is exactly its mass times the law carried by r. -/
theorem conditional_map {n : ℕ} (r : Node P root n) (E : Set Stream)
    (hm : MeasurableSet[past n] E) (he : ∀ u ∈ E, path s n u = r) :
    (streamLaw.restrict E).map (value s hC) = streamLaw E • r.law.μ := by
  have : IsFiniteMeasure (streamLaw E • r.law.μ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ,mul_one]
    exact measure_lt_top _ _
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have heq : EqOn (test s f n) (fun _ => ∫ x, f x ∂r.law.μ) E := by
    intro u hu
    unfold test
    rw [he u hu]
  rw [integral_map (f := ⇑f) (value_meas s hC).aemeasurable f.continuous.aestronglyMeasurable,
    test_identity s hC f f.continuous n E hm, setIntegral_congr_fun (past_le n _ hm) heq,
    setIntegral_const,integral_smul_measure]
  rfl

theorem law : streamLaw.map (value s hC) = s.law.μ := by
  simpa only [Measure.restrict_univ,measure_univ,one_smul] using
    conditional_map s hC s univ MeasurableSet.univ (fun _ _ => rfl)

theorem preserves : MeasurePreserving (value s hC) streamLaw s.law.μ :=
  ⟨value_meas s hC, law s hC⟩

end Anderson.Posterior.Walk
