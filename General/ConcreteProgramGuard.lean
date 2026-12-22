module

public import General.ConcreteProgramCells
public import General.IncrementMeas

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Enter the adaptively revealed clearing trial on a measurable
domain with good initial estimates. Off the domain, freeze the inputs
at a single valid realization so that every global trial inequality
retains its stated bound. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History CT
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

variable {d m : ℕ} {U : Sites d m}

def goodHeat (c K t : ℝ) (qlag : ℝ → ℝ) (a : U → ℂ) (M : Matrix U U ℝ) : Prop :=
  S6.BroadBounds c K a ∧
  (∀ x, S6.fourthRow (S6.scaledInverse t (S6.activeInverse M t a)) x ≤ (4/5)*S6.fourthCap t) ∧
  (∀ x, ‖S6.activeInverse M t a x x - a x‖ ≤ qlag t * t^S6.betaW)


variable {Ω : Type} [MeasurableSpace Ω] {c K t : ℝ} {qlag : ℝ → ℝ}
    {a : Ω → U → ℂ} {M : Ω → Matrix U U ℝ}

theorem measurable_heatInverse (ha : Measurable a) (hM : Measurable M) (t : ℝ) :
    Measurable fun ω => S6.activeInverse (M ω) t (a ω) := by
  refine Monitor.measurable_matrix_inv.comp (Measurable.of_eval_matrix _ fun x y => ?_)
  simp only [S6.dampedMatrix,Matrix.sub_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  refine Measurable.sub (Complex.measurable_ofReal.comp hM.eval_matrix)
    (measurable_const.mul ?_)
  by_cases h : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq]
    exact (measurable_pi_apply x).comp ha
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact measurable_const

theorem goodHeat_measurable (ha : Measurable a) (hM : Measurable M) :
    MeasurableSet {ω | goodHeat c K t qlag (a ω) (M ω)} := by
  have ha' (x : U) := (measurable_pi_apply x).comp ha
  have hi := measurable_heatInverse ha hM t
  have hb : MeasurableSet {ω | S6.BroadBounds c K (a ω)} := by
    have hc : MeasurableSet {_ω : Ω | 0 < c} := by by_cases h : 0 < c <;> simp [h]
    have hb' : MeasurableSet {ω | ∀ x, ‖a ω x‖ ≤ K ∧ c ≤ (a ω x).im ∧ (a ω x).im ≤ K} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun x =>
        (measurableSet_le (ha' x).norm measurable_const).inter
          ((measurableSet_le measurable_const (Complex.measurable_im.comp (ha' x))).inter
            (measurableSet_le (Complex.measurable_im.comp (ha' x)) measurable_const))
    exact hc.inter hb'
  have hr : MeasurableSet {ω | ∀ x, S6.fourthRow (S6.scaledInverse t
      (S6.activeInverse (M ω) t (a ω))) x ≤ (4/5)*S6.fourthCap t} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
    simp only [S6.fourthRow,S6.scaledInverse,Matrix.smul_apply,smul_eq_mul]
    exact Finset.measurable_sum _ fun y _ => (measurable_const.mul
      hi.eval_matrix).norm.pow_const _
  have hl : MeasurableSet {ω | ∀ x, ‖S6.activeInverse (M ω) t (a ω) x x - a ω x‖ ≤
      qlag t * t^S6.betaW} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le (hi.eval_matrix.sub (ha' x)).norm measurable_const

  exact hb.inter (hr.inter hl)

variable {α : Type} {D : Set Ω} {ω₀ : Ω} {f : Ω → α}

def freezeAt (D : Set Ω) (ω₀ : Ω) (f : Ω → α) : Ω → α :=
  D.piecewise f (fun _ => f ω₀)

theorem freezeAt_measurable [MeasurableSpace α] (hD : MeasurableSet D)
    (hf : Measurable f) : Measurable (freezeAt D ω₀ f) :=
  hf.piecewise hD measurable_const

omit [MeasurableSpace Ω] in
theorem freezeAt_eq {ω : Ω} (h : ω ∈ D) : freezeAt D ω₀ f ω = f ω :=
  piecewise_eq_of_mem _ _ _ h

omit [MeasurableSpace Ω] in
theorem freezeAt_mem (h : ω₀ ∈ D) (ω : Ω) :
    ∃ z ∈ D, ∀ {α : Type} (f : Ω → α), freezeAt D ω₀ f ω = f z := by
  by_cases hs : ω ∈ D
  · exact ⟨ω,hs,fun _ => freezeAt_eq hs⟩
  · exact ⟨ω₀,h,fun _ => piecewise_eq_of_notMem _ _ _ hs⟩

omit [MeasurableSpace Ω] in
theorem freezeAt_good (h : ω₀ ∈ D)
    (hD : ∀ ω ∈ D, goodHeat c K t qlag (a ω) (M ω)) (ω : Ω) :
    goodHeat c K t qlag (freezeAt D ω₀ a ω) (freezeAt D ω₀ M ω) := by
  obtain ⟨z,hz,he⟩ := freezeAt_mem h ω
  rw [he a,he M]
  exact hD z hz

theorem physical_of_good {B : Finset U} {order : U ≃ Fin (Fintype.card U)}
    (h : ∀ ω, goodHeat c K t qlag (a ω) (M ω))
    (hhop : ∀ ω, CT.Hops U ((M ω).map Complex.ofReal))
    (q : S6.StoppedTrial B t a (fun ω => S6.activeInverse (M ω) t (a ω)) order) :
    PhysicalTrial q c K := by
  refine ⟨fun ω => (h ω).1,fun ω => (M ω).map Complex.ofReal,hhop,fun ω => ?_⟩
  unfold S6.activeInverse S6.dampedMatrix
  congr 2
  ext x y
  by_cases he : x = y <;> simp [he]

theorem start_of_good {a : Sample d m → U → ℂ} {M : Sample d m → Matrix U U ℝ}
    (h : ∀ ω, goodHeat c K t qlag (a ω) (M ω)) :
    HeatStart t qlag a (fun ω => S6.activeInverse (M ω) t (a ω)) :=
  ⟨fun ω => (h ω).2.1,fun ω => (h ω).2.2⟩

end Anderson.Scheduling.Schedule.Replay
