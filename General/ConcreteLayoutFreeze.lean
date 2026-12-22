module

public import General.ConcreteLayoutDependence

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
For a sign retry the incoming data may be frozen before choosing an
entirely new tape. Each fixed-tape acceptance decision is a Borel
function of those data, so a finite selection can be made measurably.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes.Play
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j n : ℕ} {g H C : ℝ} {S : Finset (Torus d m)} [Nonempty ↥S]
variable {B : StageBoxes d m j g H S} {i : Fin B.cover.count} {W : Split P (rarity d)}
variable (T : B.Play i W)

def freeze (M : CMat ↥S) (r : ↥S → ℂ) : B.Play i W :=
  { T with
    M := fun _ => M
    r := fun _ => r
    matrix_known := measurable_const
    reference_known := measurable_const }

theorem Ready.freeze {T : B.Play i W} (hp : T.Ready C n) (M : CMat ↥S) (r : ↥S → ℂ) :
    (T.freeze M r).Ready C n :=
  ⟨hp.start,hp.stop,hp.rate,hp.room,hp.positive⟩

theorem frozen_remaining (M : CMat ↥S) (r : ↥S → ℂ) (ω : Sample d m) (k : ℕ) :
    (T.freeze M r).remaining k ω = T.remaining k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [remaining,remaining,ih]
    rfl

variable {X : Type} [MeasurableSpace X] {M : X → CMat ↥S} {r : X → ↥S → ℂ}
  (hM : Measurable M) (hr : Measurable r) (ω : Sample d m)

include hM hr

theorem frozen_matrix (k : ℕ) :
    Measurable fun x => (T.freeze (M x) (r x)).denominator k ω := by
  induction k with
  | zero => exact hM
  | succ k ih =>
    have hm : Measurable (fun x => (T.freeze (M x) (r x)).step k ω) := by
      change Measurable (fun x => (Real.sqrt (1-T.θ) : ℂ) * T.scalar k ω +
        (level g j m : ℂ) * (1-(T.θ : ℂ)) * r x (T.pick k ω))
      exact measurable_const.add (measurable_const.mul ((measurable_pi_apply (T.pick k ω)).comp hr))
    refine ih.add (Measurable.of_eval_matrix
      (fun x => Matrix.diagonal (Pi.single (T.pick k ω) ((T.freeze (M x) (r x)).step k ω))) ?_)
    intro a b
    by_cases h : a = b
    · subst b
      simp only [Matrix.diagonal_apply_eq, Pi.single_apply]
      exact Measurable.ite (formula_const _) hm measurable_const
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact measurable_const

theorem frozen_state (k : ℕ) (R : Finset ↥S) :
    StateMeas fun x => (T.freeze (M x) (r x)).state k R ω := by
  constructor
  · refine Measurable.of_eval_matrix _ fun a b => ?_
    change Measurable (fun x => (T.weight a.val.2 : ℂ) * T.weight b.val.2 *
      ((T.freeze (M x) (r x)).denominator k ω)⁻¹ a.val.1 b.val.1)
    exact measurable_const.mul (measurable_matrix_inv.comp (T.frozen_matrix hM hr ω k)).eval_matrix
  · refine Measurable.of_eval fun a => ?_
    change Measurable (fun x => (T.weight a.val.2 : ℂ)^2 * r x a.val.1)
    exact measurable_const.mul ((measurable_pi_apply a.val.1).comp hr)

theorem frozen_sample (C : ℝ) (a : B.Item i) (k : ℕ) :
    StronglyMeasurable fun x => (T.freeze (M x) (r x)).sample C a k ω := by
  let R := T.remaining k ω
  let s := fun x => (T.freeze (M x) (r x)).state k R ω
  have hs : StateMeas s := T.frozen_state hM hr ω k R
  have he : MeasurableSet {x | B.safe i C a R (s x)} :=
    (B.view i a R).test_variable _ _ _ _ hs
  have hh (x : X) : (T.freeze (M x) (r x)).sample C a k ω =
      (B.view i a R).value (level g j m) (s x) (ordinarySite S (T.U.order.nextSite k ω.1))
        (B.safe i C a R (s x) ∧ True) (T.scalar k ω) := by
    unfold sample read
    rw [T.frozen_remaining]
    rfl
  simp only [hh]
  exact (B.view i a R).measurable (level g j m) hs
    (ordinarySite S (T.U.order.nextSite k ω.1)) (p := fun x => B.safe i C a R (s x) ∧ True)
    (he.inter (formula_const True)) (measurable_const (a := T.scalar k ω))

def frozenValue (hp : T.Ready C n) (M : CMat ↥S) (r : ↥S → ℂ) (ω : Sample d m)
    (a : Fin (Fintype.card (B.Item i))) (k : ℕ) : CMat (Fin (B.dim i (B.index i a))) :=
  ((T.freeze M r).score (hp.freeze M r) MeasurableSet.univ).increment a (k+1) ω

theorem frozen_increment (hp : T.Ready C n)
    (a : Fin (Fintype.card (B.Item i))) (k : ℕ) :
    StronglyMeasurable fun x => T.frozenValue hp (M x) (r x) ω a k := by
  simp only [frozenValue,score_increment]
  exact StronglyMeasurable.ite (formula_const _) (T.frozen_sample hM hr ω C (B.index i a) k)
    stronglyMeasurable_const

omit hM hr in
theorem frozen_crossing (hp : T.Ready C n) {X : Type} [MeasurableSpace X]
    {M : X → CMat ↥S} {r : X → ↥S → ℂ} (hM : Measurable M) (hr : Measurable r) (ω : Sample d m) :
    MeasurableSet {x |
      ω ∈ ((T.freeze (M x) (r x)).score (hp.freeze (M x) (r x)) MeasurableSet.univ).crossing} := by
  change MeasurableSet {x | ∃ a : Fin (Fintype.card (B.Item i)), ∃ K : ℕ,
    monitorBudget (level g j m) (B.kind i (B.index i a)) <
      ‖∑ k ∈ Finset.range K, T.frozenValue hp (M x) (r x) ω a k‖}
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun K =>
    measurableSet_lt measurable_const (StronglyMeasurable.norm
      (Finset.stronglyMeasurable_fun_sum (Finset.range K)
        fun k _ => T.frozen_increment hM hr ω hp a k)).measurable

end Anderson.Scheduling.Schedule.Replay.StageBoxes.Play
