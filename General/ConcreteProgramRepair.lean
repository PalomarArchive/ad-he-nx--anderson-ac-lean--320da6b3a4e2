module

public import General.ConcreteProgramTrial

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A causally repaired residual is allowed at exceptional singular
sections. The filtration is controlled by the original queries; only
the moment identities use the almost sure equality of residuals. -/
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

def raw (k : ℕ) (ω : Experiment α ι) :=
  W.reveal.clearing g (j-startDepth g) (seeds (site (q.pivot k ω)) ω)

structure Repaired (Q : Measure α) : Prop where
  queries : ∀ k, q.history (k+1) ≤ q.history k ⊔
    MeasurableSpace.comap (raw W q site k) (borel ℝ)
  value : ∀ᵐ ω ∂W.random Q ι, ω ∈ R → ∀ k, k < q.stop ω →
    q.residual k ω = raw W q site k ω
  bound : ∀ k ω, |q.residual k ω| ≤ loss W.C (level g j m) * Real.sqrt (level g j m)
  entry : ∀ k ω, ω ∈ R → k < q.stop ω →
    ∀ A, MeasurableSet[q.history 0] A → Before (site (q.pivot k ω)) (j-startDepth g) (A ∩ R)

variable {W q site R} (Q : Measure α) [IsProbabilityMeasure Q]

omit [MeasurableSingletonClass I] in
theorem Repaired.integrable (h : Repaired W q site R Q)
    (hR : 0 < (W.random Q ι).real R)
    (k : ℕ) :
    Integrable (q.residual k) (W.conditioned Q R) ∧
    Integrable (fun ω => q.residual k ω ^ 2) (W.conditioned Q R) := by
  have := W.conditioned_prob Q hR
  let B := loss W.C (level g j m) * Real.sqrt (level g j m)
  have hm := Reads.measurable (q := q) k
  constructor
  · exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ (h.bound k))
  · refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (B^2) ?_
    exact ae_of_all _ fun ω => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.bound k _) _

omit [IsProbabilityMeasure Q] in
theorem Repaired.fresh (h : Repaired W q site R Q) (k : ℕ) (i : ι) (A : Set (Experiment α ι))
    (ha : MeasurableSet[q.history k] A) :
    Before i (j-startDepth g) ((A ∩ {ω | k < q.stop ω ∧ site (q.pivot k ω) = i}) ∩ R) :=
  gate q site R (ρ := raw W q site) h.queries h.entry (W.reveal.clearing_input g _).measurable
    (fun _ _ _ => rfl) k i A ha

theorem Repaired.moments (h : Repaired W q site R Q)
    (hR : 0 < (W.random Q ι).real R)
    (hg : 0 < g) (hs : g ≤ 1/2) (hj : startDepth g ≤ j) (hj' : 2*j ≤ m) (k : ℕ) :
    ∀ᵐ ω ∂W.conditioned Q R, k < q.stop ω →
      (W.conditioned Q R)[q.residual k | q.history k] ω = 0 ∧
      (W.conditioned Q R)[fun z => q.residual k z ^ 2 | q.history k] ω =
        level g j m-height g m := by
  obtain ⟨hi,hi'⟩ := h.integrable Q hR k
  have hh := W.pivot_moments_ae Q (E := {ω | k < q.stop ω}) hR (q.history.le k) hg hs hj hj'
    (fun ω => site (q.pivot k ω)) (q.residual k)
    (fun i => (running q k).inter (picked q site k i)) (Reads.measurable k)
    hi hi' (B := loss W.C (level g j m) * Real.sqrt (level g j m))
    (by have := W.pos; unfold loss; positivity) (fun ω _ => h.bound k ω)
    (h.value.mono fun ω hw hr => hw hr k) (h.fresh Q k)
  exact hh.2.2.2

theorem Repaired.localInput (h : Repaired W q site R Q)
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
  residual_bound := fun k ω _ _ => (h.bound k ω).trans
    (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _))
  residual_integrable := fun k => (h.integrable Q hR k).1
  residual_square_integrable := fun k => (h.integrable Q hR k).2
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


end Anderson.Split.Query
