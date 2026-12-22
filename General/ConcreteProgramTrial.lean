module

public import General.ConcreteProgramFresh
public import General.ConcreteDecayGeometry

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Derive all five probability inputs of the stopped-trial theorem
from entry-history freshness on the sites that can be queried. The
constant K in this version of TrialLocalInput must absorb the actual
logarithmic envelope at the chosen scale. -/
noncomputable section
namespace Anderson.Split.Query
open MeasureTheory Scales Set Scheduling.CT AndersonAC.S6
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p g : ℝ} {j m : ℕ} (W : Split P p)
variable {I : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
    [MeasurableSingletonClass I]
    {core : Finset I} {r : Experiment α ι → I → ℂ}
    {g0 : Experiment α ι → Matrix I I ℂ} {order : I ≃ Fin (Fintype.card I)}
    (q : StoppedTrial core (level g j m) r g0 order) (site : I ↪ ι)
    (R : Set (Experiment α ι))

structure Reads : Prop where
  queries : QueryOnly q
  value : ∀ k ω, q.residual k ω =
    W.reveal.clearing g (j-startDepth g) (seeds (site (q.pivot k ω)) ω)
  entry : ∀ k ω, ω ∈ R → k < q.stop ω →
    ∀ A, MeasurableSet[q.history 0] A → Before (site (q.pivot k ω)) (j-startDepth g) (A ∩ R)

variable {W q site R} (Q : Measure α) [IsProbabilityMeasure Q]

omit [DecidableEq ι] [Fintype ι] [MeasurableSingletonClass I] in
theorem Reads.measurable (k : ℕ) : Measurable (q.residual k) :=
  (q.residual_revealed k).measurable.mono (q.history.le _) le_rfl

omit [Fintype ι] [MeasurableSingletonClass I] in
theorem Reads.envelope (h : Reads W q site R)
    (hg : 0 < g) (hs : g ≤ 1/2) (hj : startDepth g ≤ j) (hj' : 2*j ≤ m)
    (k : ℕ) (ω : Experiment α ι) :
    |q.residual k ω| ≤ loss W.C (level g j m) * Real.sqrt (level g j m) := by
  have hη : 0 ≤ height g m := by unfold height; positivity
  have hle : height g m ≤ residual g (j-startDepth g) := by
    rw [height_eq (by omega : startDepth g ≤ m)]
    exact residual_antitone g (Nat.sub_le_sub_right (by omega : j ≤ m) _)
  rw [h.value]
  refine (W.reveal.clearing_bound W.pos hg hs hη hle _).trans ?_
  change Realization.allowance W.C (level g j m) ≤ _
  unfold loss Realization.allowance
  have hc := W.pos
  nlinarith [show 0 ≤ W.C * Real.sqrt (level g j m) *
    (1 + Real.log (level g j m)⁻¹)^2 by positivity]

omit [MeasurableSingletonClass I] in
theorem Reads.integrable (h : Reads W q site R)
    (hR : 0 < (W.random Q ι).real R)
    (hg : 0 < g) (hs : g ≤ 1/2) (hj : startDepth g ≤ j) (hj' : 2*j ≤ m) (k : ℕ) :
    Integrable (q.residual k) (W.conditioned Q R) ∧
    Integrable (fun ω => q.residual k ω ^ 2) (W.conditioned Q R) := by
  have := W.conditioned_prob Q hR
  let B := loss W.C (level g j m) * Real.sqrt (level g j m)
  have hm := Reads.measurable (q := q) k
  constructor
  · exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ (h.envelope hg hs hj hj' k))
  · refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (B^2) ?_
    exact ae_of_all _ fun ω => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.envelope hg hs hj hj' k _) _

theorem Reads.fresh (h : Reads W q site R) (k : ℕ) (i : ι) (A : Set (Experiment α ι))
    (ha : MeasurableSet[q.history k] A) :
    Before i (j-startDepth g) ((A ∩ {ω | k < q.stop ω ∧ site (q.pivot k ω) = i}) ∩ R) :=
  gate q site R (ρ := q.residual) h.queries h.entry (W.reveal.clearing_input g _).measurable
    (fun k ω _ => h.value k ω) k i A ha

theorem Reads.moments (h : Reads W q site R)
    (hR : 0 < (W.random Q ι).real R)
    (hg : 0 < g) (hs : g ≤ 1/2) (hj : startDepth g ≤ j) (hj' : 2*j ≤ m) (k : ℕ) :
    ∀ᵐ ω ∂W.conditioned Q R, k < q.stop ω →
      (W.conditioned Q R)[q.residual k | q.history k] ω = 0 ∧
      (W.conditioned Q R)[fun z => q.residual k z ^ 2 | q.history k] ω =
        level g j m-height g m := by
  obtain ⟨hi,hi'⟩ := h.integrable Q hR hg hs hj hj' k
  have hh := W.pivot_moments Q (E := {ω | k < q.stop ω}) hR (q.history.le k) hg hs hj hj'
    (fun ω => site (q.pivot k ω)) (q.residual k)
    (fun i => (running q k).inter (picked q site k i)) (Reads.measurable k)
    hi hi' (fun ω _ => h.value k ω) (h.fresh k)
  exact hh.2.2.2

theorem Reads.localInput (h : Reads W q site R)
    (hR : 0 < (W.random Q ι).real R)
    (hg : 0 < g) (hs : g ≤ 1/2) (hj : startDepth g ≤ j) (hj' : 2*j ≤ m)
    {d : ℕ} {c K Cloc ell : ℝ} {dist : I → I → ℝ}
    {collapsed : ℕ → Experiment α ι → I → I → ℝ}
    (hK : 4 ≤ K) (hL : loss W.C (level g j m) ≤ K)
    (H : TrialGeometry q d c K Cloc dist collapsed ell) :
    TrialLocalInput q (W.conditioned Q R) d c K Cloc dist collapsed ell where
  dist_nonneg := H.dist_nonneg
  dist_symm := H.dist_symm
  dist_triangle := H.dist_triangle
  dist_self := H.dist_self
  ell_lower := H.ell_lower
  ell_upper := H.ell_upper
  core_ball := H.core_ball
  shells := H.shells
  volume := H.volume
  metric := H.metric
  range_geometry := H.range_geometry
  resolvent_decay := H.resolvent_decay
  residual_bound := fun k ω _ _ => (h.envelope hg hs hj hj' k ω).trans
    (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _))
  residual_integrable := fun k => (h.integrable Q hR hg hs hj hj' k).1
  residual_square_integrable := fun k => (h.integrable Q hR hg hs hj hj' k).2
  residual_mean := by
    intro k
    filter_upwards [h.moments Q hR hg hs hj hj' k] with ω hw hk _
    exact (hw hk).1
  residual_variance := by
    intro k
    refine ⟨fun _ => height g m,stronglyMeasurable_const,?_⟩
    filter_upwards [h.moments Q hR hg hs hj hj' k] with ω hw hk _
    have ht := level_pos hg j m
    exact ⟨div_nonneg (by unfold height; positivity) ht.le,
      (clearing_ratio hg (by linarith) hj hj').trans (mul_le_mul_of_nonneg_right hK ht.le),
      (hw hk).2⟩


structure HeatEstimate (μ : Measure ℝ) (t L : ℝ) (r G : ℂ) : Prop where
  bounded : ∀ᵐ y ∂μ, ‖heatCoefficient t r G y‖ ≤ L ∧ 1 + ((y : ℂ) + t * r) * G ≠ 0
  centered : ‖(∫ y, heatCoefficient t r G y ∂μ) - (Real.sqrt t:ℂ) * (G-r)‖ ≤ L*t
  second : ‖(∫ y, heatCoefficient t r G y ^ 2 ∂μ) - 1‖ ≤ L * Real.sqrt t
  norm_second : |(∫ y, ‖heatCoefficient t r G y‖ ^ 2 ∂μ) - 1| ≤ L * Real.sqrt t

def scalarState (r G : ℂ) : AndersonAC.S45.State Unit :=
  ⟨fun _ _ => G,fun _ => r⟩

theorem heat_of_gamma {μ : Measure ℝ} {t L : ℝ} {r G : ℂ}
    (h : LogLoss.GammaEstimate μ t L (scalarState r G) () id) :
    HeatEstimate μ t L r G := by
  have he (y : ℝ) : heatCoefficient t r G y =
      -AndersonAC.S45.gamma t (scalarState r G) () (id y) := neg_div _ _
  constructor
  · filter_upwards [h.pointwise] with y hy
    rw [he,norm_neg]
    exact hy
  · simp only [he,integral_neg, ← neg_add',norm_neg]
    exact h.centered
  · simp only [he,neg_sq]
    exact h.second
  · simp only [he,norm_neg]
    exact h.norm_second

theorem Reads.coefficient (h : Reads W q site R)
    (hR : 0 < (W.random Q ι).real R)
    (hg : 0 < g) (hs : g ≤ 1/2) (hj : startDepth g ≤ j) (hj' : 2*j ≤ m)
    {C L : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L) (hloss : loss W.C (level g j m) ≤ L)
    (ht' : level g j m ≤ 1) (hsmall : Real.sqrt (level g j m)*L < (4*C^2)⁻¹) (k : ℕ) :
    letI := W.conditioned_prob Q hR
    ∀ᵐ ω ∂W.conditioned Q R, k < q.stop ω →
      ∀ a b : ℂ, ‖b‖ + ‖a‖ ≤ C →
      HeatEstimate (pivotKernel (W.conditioned Q R) (q.history k) (q.residual k) ω)
        (level g j m) (60*C^5*L + 4*C) a b := by
  obtain ⟨hi,hi'⟩ := h.integrable Q hR hg hs hj hj' k
  have hh := W.pivot_gamma Q (E := {ω | k < q.stop ω}) hR (q.history.le k) hg hs hj hj'
    (fun ω => site (q.pivot k ω)) (q.residual k)
    (fun i => (running q k).inter (picked q site k i)) (Reads.measurable k)
    hi hi' (fun ω _ => h.value k ω) (h.fresh k) hC hL hloss ht' hsmall
  filter_upwards [hh] with ω hw hk a b hab
  exact heat_of_gamma (hw hk Unit (scalarState a b) () hab)

end Anderson.Split.Query
