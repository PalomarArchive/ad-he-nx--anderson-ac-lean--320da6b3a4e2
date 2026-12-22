module

public import General.ConcreteLayoutCausal

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The resulting trial reads only the selected site at each transition.
Whenever the queried principal minors are nonsingular, the corrected
scalar agrees exactly with the requested physical value.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Rescue
open MeasureTheory AndersonAC.S6 AndersonAC.AgentS6Construct
open scoped Classical

variable {ι Ω : Type} [DecidableEq ι] [MeasurableSpace ι]

theorem Partial.honest (s : Partial ι) (M : Matrix ι ι ℝ) (L : ℝ)
    (x : ι) (v : ι → ℝ) (hs : ∀ i ∈ s.seen, s.values i = v i)
    (hv : ∀ T ⊆ insert x s.seen, Partial.unitAt M v T) :
    ∀ i ∈ insert x s.seen, (s.extend M L x (v x)).values i = v i := by
  by_cases hx : x ∈ s.seen
  · simpa [Partial.extend,hx] using hs
  have he : ∀ i ∈ insert x s.seen, (s.put x (v x)).values i = v i := by
    intro i hi
    by_cases h : i = x
    · simp [Partial.put,h]
    · exact (Function.update_of_ne h _ _).trans (hs _ ((Finset.mem_insert.mp hi).resolve_left h))
  have hg : (s.put x (v x)).Good M :=
    fun T hT => (Partial.unitAt_congr _ _ _ T (fun i hi => he i (hT hi))).mpr (hv T hT)
  rw [Partial.corrected _ _ _ _ _ hx hg]
  exact he

namespace Input
variable [Fintype ι] [MeasurableSpace Ω] [Nonempty ι] (D : Input ι Ω)

theorem true_values (ω : Ω) (k : ℕ)
    (hu : ∀ T ⊆ (D.reveal k ω).seen, Partial.unitAt (D.M0 ω) (fun x => D.ξ x ω) T) :
    ∀ i ∈ (D.reveal k ω).seen, (D.reveal k ω).values i = D.ξ i ω := by
  induction k with
  | zero => simp [reveal,Partial.blank]
  | succ k ih =>
    rw [seen_succ] at hu ⊢
    rw [reveal_succ]
    exact (D.reveal k ω).honest (D.M0 ω) D.L (D.pivot k ω) (fun x => D.ξ x ω)
      (ih (fun T hT => hu T (hT.trans (Finset.subset_insert _ _)))) hu

abbrev finalField := D.field (heatLimit D.t)

variable {D} (q : D.trial)

structure Agrees : Prop where
  history : ∀ k, q.history k = queryHistory D.F0 q.pivot q.residual k
  pivots : ∀ k, k ≤ heatLimit D.t → q.pivot k = D.pivot k
  samples : ∀ k ω, q.residual k ω = D.finalField (q.pivot k ω) ω

namespace Agrees
variable {q} (h : Agrees q)
include h

theorem initial : q.history 0 = D.F0 := by
  rw [h.history]
  simp [queryHistory]

theorem sample {k : ℕ} (hk : k < heatLimit D.t) (ω : Ω) :
    q.residual k ω = (D.reveal (k+1) ω).values (q.pivot k ω) := by
  rw [h.samples,h.pivots k hk.le]
  exact D.value hk ω

theorem update {k : ℕ} (hk : k < heatLimit D.t) (ω : Ω) : D.reveal (k+1) ω =
    (D.reveal k ω).put (q.pivot k ω) (q.residual k ω) := by
  rw [h.sample hk,h.pivots k hk.le,reveal_succ]
  exact Partial.extend_eq_put _ _ _ _ _

theorem bounded (k : ℕ) (ω : Ω) : |q.residual k ω| ≤ D.L := by
  rw [h.samples]
  exact (D.valid _ ω).2.1 _

theorem values (ω : Ω) (k : ℕ) (hk : k < q.stop ω)
    (hu : ∀ T ⊆ (Finset.range (k+1)).image (fun n => q.pivot n ω),
      Partial.unitAt (D.M0 ω) (fun x => D.ξ x ω) T) :
    q.residual k ω = D.ξ (q.pivot k ω) ω := by
  have hn := hk.trans_le (q.finite_stop ω)
  have he : (D.reveal (k+1) ω).seen =
      (Finset.range (k+1)).image (fun n => q.pivot n ω) := by
    rw [seen]
    exact Finset.image_congr (fun n h' =>
      congrFun (h.pivots n ((Finset.mem_range.mp h').le.trans hn)).symm ω)
  rw [← he] at hu
  rw [h.sample hn]
  exact D.true_values ω _ hu _ (by rw [he]; exact Finset.mem_image_of_mem _ (by simp))

variable [MeasurableSingletonClass ι]

theorem adapted (k : ℕ) (hk : k ≤ heatLimit D.t) :
    Measurable[q.history k] (D.reveal k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have he : D.reveal (k+1) =
        fun ω => (D.reveal k ω).put (q.pivot k ω) (q.residual k ω) :=
      funext (h.update hk)
    rw [he]
    exact @Partial.put_meas ι Ω (q.history (k+1)) _ _ _ _ _ _ _
      ((ih (Nat.le_of_succ_le hk)).mono (q.history.mono (Nat.le_succ k)) le_rfl)
      ((q.pivot_predictable k).mono (q.history.mono (Nat.le_succ k)) le_rfl)
      (q.residual_revealed k).measurable

@[instance_reducible] def next (q : D.trial) (k : ℕ) : MeasurableSpace Ω :=
  q.history k ⊔ MeasurableSpace.comap (fun ω => D.ξ (q.pivot k ω) ω) (borel ℝ)

theorem measurable_residual (k : ℕ) : Measurable[next q k] (q.residual k) := by
  have hle : q.history k ≤ next q k := le_sup_left
  have hy : Measurable[next q k] (fun ω => D.ξ (q.pivot k ω) ω) :=
    Measurable.of_comap_le le_sup_right
  have hM : Measurable[next q k] D.M0 := D.hM0.mono
    (by rw [← h.initial]; exact (q.history.mono (Nat.zero_le k)).trans hle) le_rfl
  have hp := (q.pivot_predictable k).mono hle le_rfl
  by_cases hk : k < heatLimit D.t
  · have hs := @Partial.extend_meas ι Ω (next q k) _ _ _ _ D.L _ _ _ _ ((h.adapted k hk.le).mono hle le_rfl) hM hp hy
    have hr : Measurable[next q k] (D.reveal (k+1)) := by
      rw [h.pivots k hk.le] at hs
      exact hs
    rw [show q.residual k = fun ω => (D.reveal (k+1) ω).values (q.pivot k ω)
      from funext (h.sample hk)]
    exact measurable_eval_at (mα := next q k) (f := fun ω => (D.reveal (k+1) ω).values)
      (fun i => @Measurable.eval Ω ι (fun _ => ℝ) (next q k) _ i _ (@Partial.values_meas ι Ω (next q k) _ hr)) hp
  · have hs := (h.adapted _ le_rfl).mono ((q.history.mono (not_lt.mp hk)).trans hle) le_rfl
    have hr := @Partial.complete_meas ι Ω (next q k) _ _ _ _ D.L _ _ hs hM
    rw [show q.residual k = fun ω => D.finalField (q.pivot k ω) ω
      from funext (h.samples k)]
    exact measurable_eval_at (mα := next q k) (f := fun ω i => D.finalField i ω)
      (fun i => @Measurable.eval Ω ι (fun _ => ℝ) (next q k) _ i _ (@Partial.values_meas ι Ω (next q k) _ hr)) hp

theorem queries (k : ℕ) : q.history (k+1) ≤ q.history k ⊔
    MeasurableSpace.comap (fun ω => D.ξ (q.pivot k ω) ω) (borel ℝ) := by
  rw [h.history (k+1)]
  refine sup_le ?_ (iSup₂_le fun j hj => sup_le ?_ ?_)
  · rw [← h.initial]
    exact (q.history.mono (Nat.zero_le k)).trans le_sup_left
  · exact (q.pivot_predictable j).comap_le.trans
      ((q.history.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans le_sup_left)
  by_cases h' : j = k
  · subst j
    exact (h.measurable_residual k).comap_le
  · have h' : j+1 ≤ k := by have := Finset.mem_range.mp hj; omega
    exact (q.residual_revealed j).measurable.comap_le.trans
      ((q.history.mono h').trans le_sup_left)

end Agrees

variable (D) [MeasurableSingletonClass ι]

theorem construct : ∃ q : D.trial, D.Realizes q := by
  obtain ⟨q,hh,hm,hp,hs,ho⟩ :=
    construct_identified D.core D.t D.c D.K D.r D.M0 D.finalField D.F0 D.order
      D.ht D.hl D.hN D.hr D.hM D.strongly_M0 D.strongly_r (D.field_meas _) D.hF
      (fun ω => (D.valid _ ω).1)
  have h : Agrees (D := D) q := by
    refine ⟨hh,fun k hk => ?_,fun k ω => ?_⟩
    · rw [hp]
      exact funext (D.predict_eq hk)
    · rw [hp,hs]
      rfl
  exact ⟨q,h.initial,hm,h.queries,h.bounded,h.values,ho⟩

end Input
end Anderson.Scheduling.Schedule.Replay.Rescue
