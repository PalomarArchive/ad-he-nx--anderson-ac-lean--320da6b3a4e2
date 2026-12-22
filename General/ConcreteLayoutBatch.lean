module

public import General.ConcreteLayoutPass
public import General.ConcreteContinuationRead
public import General.ConcreteLayoutTests
public import General.Gates

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Run a single tile starting from a given incoming Schur denominator.
Each slot adds only its own scalar pivot to that matrix. The denominator
and the reference diagonal at entry can be arbitrary measurable
functions of the past. This construction also covers frozen retries.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j : ℕ} {g H : ℝ} {S : Finset (Torus d m)}
variable (B : StageBoxes d m j g H S) (i : Fin B.cover.count)

abbrev Numbers (S : Finset (Torus d m)) := Fin (Fintype.card ↥S)

def location (S : Finset (Torus d m)) : Numbers S ≃ ↥S := (Fintype.equivFin ↥S).symm

def physicalSite (S : Finset (Torus d m)) : Numbers S ↪ Torus d m :=
  (location S).toEmbedding.trans (Function.Embedding.subtype _)

variable [Nonempty ↥S]

def batch (job : ℕ) (aux : Numbers S ↪ ℕ) (active : Numbers S → Bool) :=
  reserve d m g job (B.numbered i) (physicalSite S) aux active

structure Play (W : Split P (rarity d)) where
  job : ℕ
  aux : Numbers S ↪ ℕ
  active : Numbers S → Bool
  v : ℝ
  f : Stream → ℝ
  mode : Read W g m j v f
  variance : ∀ x, active x = false → v = level g j m
  θ : ℝ
  initialLive : Finset ↥S
  M : Sample d m → CMat ↥S
  r : Sample d m → ↥S → ℂ
  matrix_known : Measurable[(B.batch i job aux active).history (j-startDepth g) 0] M
  reference_known : Measurable[(B.batch i job aux active).history (j-startDepth g) 0] r

namespace Play
variable {B i} {W : Split P (rarity d)} (T : B.Play i W)

def U := B.batch i T.job T.aux T.active

theorem size : T.U.order.sites.card = (B.slots i).card := B.numbered_card i

def history := T.U.history (j-startDepth g)

def pick (k : ℕ) (ω : Sample d m) := location S (T.U.order.nextSite k ω.1)

def scalar := T.U.input T.active T.f T.v

def step (k : ℕ) (ω : Sample d m) : ℂ :=
  (Real.sqrt (1-T.θ) : ℂ) * T.scalar k ω +
    (level g j m : ℂ) * (1-(T.θ : ℂ)) * T.r ω (T.pick k ω)

def remaining : ℕ → Sample d m → Finset ↥S
  | 0, _ => T.initialLive
  | k+1, ω => (remaining k ω).erase (T.pick k ω)

def denominator : ℕ → Sample d m → CMat ↥S
  | 0, ω => T.M ω
  | k+1, ω => denominator k ω + Matrix.diagonal (Pi.single (T.pick k ω) (T.step k ω))

def weight (b : Bool) : ℝ := Real.sqrt (Real.sqrt (if b then T.θ else 1-T.θ))

def state (k : ℕ) (R : Finset ↥S) (ω : Sample d m) :
    S45.State (SplitSweep.ports R) where
  g x y := (T.weight x.val.2 : ℂ) * T.weight y.val.2 * (T.denominator k ω)⁻¹ x.val.1 y.val.1
  r x := (T.weight x.val.2 : ℂ)^2 * T.r ω x.val.1

theorem pick_known (k : ℕ) :
    @Measurable _ ↥S (T.history (k+1)) ⊤ (T.pick k) :=
  fun {A} _ => T.U.next_known (j-startDepth g) k (t := location S ⁻¹' A) trivial

theorem scalar_known (k : ℕ) : Measurable[T.history (k+1)] (T.scalar k) :=
  T.U.input_adapted T.active T.f T.v T.mode.measurable _ _

theorem reference (k : ℕ) : Measurable[T.history k] T.r :=
  T.reference_known.mono (T.history.mono (Nat.zero_le k)) le_rfl

theorem remaining_known (k : ℕ) :
    ∀ R, MeasurableSet[T.history k] {ω | T.remaining k ω = R} := by
  induction k with
  | zero =>
    intro R
    let _ : MeasurableSpace (Sample d m) := T.history 0
    exact formula_const (α := Sample d m) (T.initialLive = R)
  | succ k ih =>
    let _ : MeasurableSpace (Sample d m) := T.history (k+1)
    intro R
    have hh (A : Finset ↥S) : MeasurableSet {ω | T.remaining k ω = A} :=
      T.history.mono (Nat.le_succ k) _ (ih A)
    exact switch_predicate hh (p := fun A ω => A.erase (T.pick k ω) = R)
      (fun A => T.pick_known k (t := {x | A.erase x = R}) trivial)

theorem step_known (k : ℕ) : Measurable[T.history (k+1)] (T.step k) := by
  let _ : MeasurableSpace (Sample d m) := T.history (k+1)
  have he : (fun ω => T.r ω (T.pick k ω)) =
      fun ω => ∑ x, if T.pick k ω = x then T.r ω x else 0 := by
    funext ω
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  have hm : Measurable (fun ω => T.r ω (T.pick k ω)) := by
    rw [he]
    exact Finset.measurable_sum _ fun x _ => Measurable.ite
      (T.pick_known k (t := {x}) trivial) ((measurable_pi_apply x).comp (T.reference _))
      measurable_const
  exact (measurable_const.mul (Complex.measurable_ofReal.comp (T.scalar_known k))).add
    (measurable_const.mul hm)

theorem denominator_known (k : ℕ) : Measurable[T.history k] (T.denominator k) := by
  induction k with
  | zero => exact T.matrix_known
  | succ k ih =>
    let _ : MeasurableSpace (Sample d m) := T.history (k+1)
    have hm : Measurable (T.denominator k) :=
      ih.mono (T.history.mono (Nat.le_succ k)) le_rfl
    refine hm.add (Measurable.of_eval_matrix
      (fun ω => Matrix.diagonal (Pi.single (T.pick k ω) (T.step k ω))) ?_)
    intro x y
    by_cases h : x = y
    · subst y
      simp only [Matrix.diagonal_apply_eq, Pi.single_apply]
      exact Measurable.ite (T.pick_known k (t := {u | x = u}) trivial)
        (T.step_known k) measurable_const
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact measurable_const

theorem state_known (k : ℕ) (R : Finset ↥S) :
    let _ : MeasurableSpace (Sample d m) := T.history k
    StateMeas (T.state k R) := by
  let _ : MeasurableSpace (Sample d m) := T.history k
  constructor
  · exact Measurable.of_eval_matrix _ fun x y => measurable_const.mul
      (measurable_matrix_inv.comp (T.denominator_known k)).eval_matrix
  · exact Measurable.of_eval fun x => measurable_const.mul
      ((measurable_pi_apply x.val.1).comp (T.reference k))

end Play
end Anderson.Scheduling.Schedule.Replay.StageBoxes
