module

public import General.ConcreteLayoutInput

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The partial diagonal, the bounded correction rule, and deterministic completions
are measurable. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Rescue.Partial
open MeasureTheory Set Matrix
open scoped Classical

variable {ι Ω : Type} [MeasurableSpace Ω] [DecidableEq ι] [MeasurableSpace ι]

omit [DecidableEq ι] [MeasurableSpace ι] in
theorem seen_meas {s : Ω → Partial ι} (hs : Measurable s) :
    Measurable (fun ω => (s ω).seen) :=
  (measurable_comap_iff.mp hs).fst

omit [DecidableEq ι] [MeasurableSpace ι] in
theorem values_meas {s : Ω → Partial ι} (hs : Measurable s) :
    Measurable (fun ω => (s ω).values) :=
  (measurable_comap_iff.mp hs).snd

variable [Fintype ι] [MeasurableSingletonClass ι]

theorem put_meas {s : Ω → Partial ι} {x : Ω → ι} {y : Ω → ℝ}
    (hs : Measurable s) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω => (s ω).put (x ω) (y ω)) := by
  apply measurable_comap_iff.mpr
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_of_countable (fun z : ι × Finset ι => insert z.1 z.2)).comp
      (hx.prodMk (seen_meas hs))
  · apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun ω => Function.update (s ω).values (x ω) (y ω) i)
    simp only [Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hx) hy (values_meas hs).eval

omit [Fintype ι] [MeasurableSingletonClass ι] [MeasurableSpace ι] in
theorem unitAt_meas {M : Ω → Matrix ι ι ℝ} {v : Ω → ι → ℝ}
    (hM : Measurable M) (hv : Measurable v) (T : Finset ι) :
    MeasurableSet {ω | unitAt (M ω) (v ω) T} := by
  have hh : Measurable (fun ω (i j : T) => (M ω + Matrix.diagonal (v ω)) i j) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    simp only [Matrix.add_apply,Matrix.diagonal_apply]
    by_cases h : i.val = j.val
    · simp only [h,ite_true]
      exact hM.eval_matrix.add hv.eval
    · simp only [h,ite_false]
      exact hM.eval_matrix.add measurable_const
  have hc : Continuous (fun v : T → T → ℝ => Matrix.det (Matrix.of v)) :=
    (show Continuous (fun v : T → T → ℝ => Matrix.of v) from continuous_id).matrix_det
  simp only [unitAt,isUnit_iff_ne_zero]
  exact (measurableSet_eq_fun (hc.measurable.comp hh) measurable_const).compl

omit [MeasurableSingletonClass ι] [MeasurableSpace ι] in
theorem good_meas {s : Ω → Partial ι} {M : Ω → Matrix ι ι ℝ}
    (hs : Measurable s) (hM : Measurable M) :
    MeasurableSet {ω | (s ω).Good (M ω)} := by
  simp only [Good,ofPred_forall]
  refine MeasurableSet.iInter fun T => ?_
  have h : MeasurableSet {ω | T ⊆ (s ω).seen} :=
    seen_meas hs (Set.to_countable {A : Finset ι | T ⊆ A}).measurableSet
  have he : {ω | ∀ _ : T ⊆ (s ω).seen, unitAt (M ω) (s ω).values T} =
      {ω | T ⊆ (s ω).seen}ᶜ ∪ {ω | unitAt (M ω) (s ω).values T} := by
    ext ω
    simp [imp_iff_not_or]
  rw [he]
  exact h.compl.union (unitAt_meas hM (values_meas hs) _)

omit [Fintype ι] [MeasurableSingletonClass ι] [DecidableEq ι] [MeasurableSpace ι] in
theorem candidate_meas (L : ℝ) {y : Ω → ℝ} (hy : Measurable y) (n : ℕ) :
    Measurable (fun ω => candidate L (y ω) n) := by
  cases n
  · exact hy
  · exact measurable_const

theorem reject_meas (L : ℝ) (n : ℕ) : MeasurableSet (rejection (ι := ι) L n) :=
  (good_meas (put_meas measurable_fst measurable_snd.snd.fst
    (candidate_meas L measurable_snd.snd.snd n)) measurable_snd.fst).compl

theorem extend_meas (L : ℝ) {s : Ω → Partial ι} {M : Ω → Matrix ι ι ℝ}
    {x : Ω → ι} {y : Ω → ℝ} (hs : Measurable s) (hM : Measurable M)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω => (s ω).extend (M ω) L (x ω) (y ω)) := by
  have hu := hs.prodMk (hM.prodMk (hx.prodMk hy))
  have hχ := (Retry.selected_meas _ (reject_meas (ι := ι) L)).comp hu
  have hc : Measurable (fun z : Ω × ℕ => candidate L (y z.1) z.2) :=
    measurable_from_prod_countable_left (candidate_meas L hy)
  have hm : MeasurableSet {ω | x ω ∈ (s ω).seen} :=
    (hx.prodMk (seen_meas hs)) (Set.to_countable {z : ι × Finset ι | z.1 ∈ z.2}).measurableSet
  exact Measurable.ite hm hs (put_meas hs hx (hc.comp (measurable_id.prodMk hχ)))

theorem fill_meas (L : ℝ) {s : Ω → Partial ι} {M : Ω → Matrix ι ι ℝ}
    (hs : Measurable s) (hM : Measurable M) (xs : List ι) :
    Measurable (fun ω => (s ω).fill (M ω) L xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih => exact ih (extend_meas L hs hM measurable_const measurable_const)

theorem complete_meas (L : ℝ) {s : Ω → Partial ι} {M : Ω → Matrix ι ι ℝ}
    (hs : Measurable s) (hM : Measurable M) :
    Measurable (fun ω => (s ω).complete (M ω) L) :=
  fill_meas L hs hM Finset.univ.toList

end Anderson.Scheduling.Schedule.Replay.Rescue.Partial
