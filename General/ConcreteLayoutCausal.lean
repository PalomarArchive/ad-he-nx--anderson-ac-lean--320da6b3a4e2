module

public import General.ConcreteLayoutConstruct
public import General.ConcreteLayoutMinorMeas

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Reveal one scalar at a time. To predict which site is asked for, temporarily
complete the revealed diagonal by measurable choices. The next pivot agrees
with the one obtained using any later such completion.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Rescue.Input
open MeasureTheory AndersonAC.S6 AndersonAC.AgentS6Construct
open scoped Classical

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] [DecidableEq ι]
  [MeasurableSpace ι] [Nonempty ι] (D : Input ι Ω)

def completed (s : Ω → Partial ι) (x : ι) (ω : Ω) : ℝ :=
  ((s ω).complete (D.M0 ω) D.L).values x

def predict (s : Ω → Partial ι) (k : ℕ) :=
  pivotAt D.core D.t D.r D.M0 D.hM (D.completed s) D.order k

def reveal : ℕ → Ω → Partial ι
  | 0 => fun _ => Partial.blank ι
  | k+1 => fun ω =>
    let x := D.predict (reveal k) k ω
    (reveal k ω).extend (D.M0 ω) D.L x (D.ξ x ω)

def field (k : ℕ) := D.completed (D.reveal k)

def pivot (k : ℕ) := D.predict (D.reveal k) k

theorem reveal_succ (k : ℕ) (ω : Ω) : D.reveal (k+1) ω =
    (D.reveal k ω).extend (D.M0 ω) D.L (D.pivot k ω) (D.ξ (D.pivot k ω) ω) := rfl

theorem good_bounded (k : ℕ) (ω : Ω) :
    (D.reveal k ω).Good (D.M0 ω) ∧ (D.reveal k ω).Bounded D.L := by
  induction k with
  | zero => exact ⟨Partial.blank_good _,Partial.blank_bounded D.hL.le⟩
  | succ k ih =>
    rw [reveal_succ]
    exact ⟨Partial.extend_good _ _ _ _ _ ih.1 D.hL,
      Partial.extend_bounded _ _ _ _ _ ih.2 D.hL (D.hbound _ _)⟩

theorem valid (k : ℕ) (ω : Ω) :
    (∀ T, Partial.unitAt (D.M0 ω) (fun x => D.field k x ω) T) ∧
    (∀ x, |D.field k x ω| ≤ D.L) ∧
    ∀ x ∈ (D.reveal k ω).seen, D.field k x ω = (D.reveal k ω).values x :=
  (D.reveal k ω).complete_valid _ _ (D.good_bounded k ω).1 D.hL (D.good_bounded k ω).2

section Measurable
variable [MeasurableSingletonClass ι]

theorem field_meas_of (k : ℕ) (hs : Measurable (D.reveal k)) (x : ι) :
    Measurable (D.field k x) :=
  (Partial.values_meas (Partial.complete_meas D.L hs (D.hM0.mono D.hF le_rfl))).eval

theorem reveal_meas (k : ℕ) : Measurable (D.reveal k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hp : Measurable (D.pivot k) :=
      measurable_predicted D.core D.t D.c D.K D.r D.M0 _ D.F0 D.order D.ht D.hr
        D.hM D.strongly_M0 D.strongly_r (D.field_meas_of k ih) D.hF
        (fun ω => (D.valid k ω).1) k
    have hy : Measurable (fun ω => D.ξ (D.pivot k ω) ω) :=
      measurable_eval_at (f := fun ω x => D.ξ x ω) D.hξ hp
    exact Partial.extend_meas D.L ih (D.hM0.mono D.hF le_rfl) hp hy

theorem field_meas (k : ℕ) (x : ι) : Measurable (D.field k x) :=
  D.field_meas_of k (D.reveal_meas k) x

end Measurable

theorem seen_succ (k : ℕ) (ω : Ω) :
    (D.reveal (k+1) ω).seen = insert (D.pivot k ω) (D.reveal k ω).seen := by
  rw [reveal_succ,Partial.seen_extend]

theorem seen (k : ℕ) (ω : Ω) : (D.reveal k ω).seen =
    (Finset.range k).image (fun n => D.pivot n ω) := by
  induction k with
  | zero => simp [reveal,Partial.blank]
  | succ k ih => rw [seen_succ,ih,Finset.range_add_one,Finset.image_insert]

theorem stable {k l : ℕ} (h : k ≤ l) (ω : Ω) {x : ι} (hx : x ∈ (D.reveal k ω).seen) :
    x ∈ (D.reveal l ω).seen ∧ (D.reveal l ω).values x = (D.reveal k ω).values x := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨hx,rfl⟩
  | succ l _ ih =>
    refine ⟨by rw [seen_succ]; exact Finset.mem_insert_of_mem ih.1,?_⟩
    rw [reveal_succ,Partial.unchanged _ _ _ _ _ ih.1,ih.2]

theorem value {k l : ℕ} (h : k < l) (ω : Ω) :
    D.field l (D.pivot k ω) ω = (D.reveal (k+1) ω).values (D.pivot k ω) := by
  have hx : D.pivot k ω ∈ (D.reveal (k+1) ω).seen := by
    rw [seen_succ]; exact Finset.mem_insert_self _ _
  obtain ⟨hx',hv⟩ := D.stable h ω hx
  exact ((D.valid l ω).2.2 _ hx').trans hv

omit [MeasurableSpace ι] [MeasurableSpace Ω] in
theorem cursor_congr {core : Finset ι} (t l : ℝ) (N : ℕ) (r : ι → ℂ)
    (g0 : Matrix ι ι ℂ) (ξ ζ : ι → ℝ) (order : ι ≃ Fin (Fintype.card ι))
    (k : ℕ) (q : TrialCursor core)
    (h : ξ (selectedPivot t r q.state q.previousRidge order) =
      ζ (selectedPivot t r q.state q.previousRidge order)) :
    cursorStep t l N r g0 ξ order k q = cursorStep t l N r g0 ζ order k q := by
  unfold cursorStep
  unfold selectedPivot at h
  cases q.running <;> simp only [h]

def cursor (n : ℕ) (ω : Ω) :=
  runAt D.core D.t D.r D.M0 D.hM (D.field n) D.order ω

theorem cursor_succ (n k : ℕ) (ω : Ω) :
    D.cursor n ω (k+1) = cursorStep D.t (leverageScale D.t) (heatLimit D.t)
      (D.r ω) (activeInverse (D.M0 ω) D.t (D.r ω))
      (fun x => D.field n x ω) D.order k (D.cursor n ω k) := rfl

theorem consistent (k : ℕ) (ω : Ω) {l n : ℕ} (hl : k ≤ l) (hn : k ≤ n) :
    D.cursor l ω k = D.cursor n ω k := by
  induction k generalizing l n with
  | zero => rfl
  | succ k ih =>
    rw [cursor_succ,cursor_succ,ih (Nat.le_of_succ_le hl) le_rfl,
      ih (Nat.le_of_succ_le hn) le_rfl]
    apply cursor_congr
    exact (D.value hl ω).trans (D.value hn ω).symm

theorem predict_eq {k l : ℕ} (h : k ≤ l) (ω : Ω) :
    pivotAt D.core D.t D.r D.M0 D.hM (D.field l) D.order k ω = D.pivot k ω := by
  change selectedPivot D.t (D.r ω) (D.cursor l ω k).state
      (D.cursor l ω k).previousRidge D.order = _
  rw [D.consistent k ω h le_rfl]
  rfl

end Anderson.Scheduling.Schedule.Replay.Rescue.Input
