module

public import General.ConcreteLayoutBatch
public import General.ConcreteLayoutMonitors
public import General.ConcreteContinuationEnergy

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Numerical scores on the actual finite batch. An unsafe prestate makes
the evaluator zero. Both the guard and each candidate site response
are measurable before the rank of the next slot is consumed.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j n : ℕ} {g H C : ℝ} {S : Finset (Torus d m)}
variable (B : StageBoxes d m j g H S) (i : Fin B.cover.count)

def energyAt (R : Finset ↥S) : Form (SplitSweep.ports R) :=
  spatialEnergy (fun x : SplitSweep.ports R => B.cover.site x.val)
    (initial g m * level g j m) B.cover.energy

def charge (S : Finset (Torus d m)) : Form (↥S × Bool) :=
  fun y => pull S (Data.lattice d m) ((⟨Prod.fst,0⟩ : PortMap (↥S × Bool) ↥S).sumCharge y)

def dual (S : Finset (Torus d m)) (t : ℝ) : Form (↥S × Bool) :=
  fun y => l2sq y + t * charge S y

def view (a : B.Item i) (R : Finset ↥S) :=
  (B.item i a).screenCols (B.cover.coords i).B (SplitSweep.ports R)
    (B.cols i a) (B.energyAt R)

def safe (C : ℝ) (a : B.Item i) (R : Finset ↥S) (s : S45.State (SplitSweep.ports R)) : Prop :=
  (B.view i a R).test (level g j m) C (pull (SplitSweep.ports R) (charge S))
    (pull (SplitSweep.ports R) (dual S (level g j m))) s

def ordinarySite (S : Finset (Torus d m)) : Numbers S ↪ ↥S × Bool :=
  (location S).toEmbedding.trans (SplitSweep.ordinaryEmb ↥S)

namespace Play
variable [Nonempty ↥S] {B i} {W : Split P (rarity d)} (T : B.Play i W)

def read (C : ℝ) (a : B.Item i) (k : ℕ) (ω : Sample d m) (x : Numbers S) (z : ℝ) :=
  let R := T.remaining k ω
  let s := T.state k R ω
  (B.view i a R).value (level g j m) s (ordinarySite S x) (B.safe i C a R s ∧ True) z

theorem read_known (C : ℝ) (a : B.Item i) (k : ℕ) (x : Numbers S) :
    @StronglyMeasurable ((Sample d m) × ℝ) (CMat (Fin (B.dim i a))) _
      ((T.history k).prod (borel ℝ)) (fun v => T.read C a k v.1 x v.2) := by
  let _ : MeasurableSpace (Sample d m) := T.history k
  refine switch_values (l := fun v : Sample d m × ℝ => T.remaining k v.1)
    (f := fun R v => (B.view i a R).value (level g j m) (T.state k R v.1) (ordinarySite S x)
      (B.safe i C a R (T.state k R v.1) ∧ True) v.2)
    (fun R => (T.remaining_known k R).preimage measurable_fst) ?_
  intro R
  have hs : StateMeas (T.state k R) := T.state_known k R
  have h : StateMeas (fun v : Sample d m × ℝ => T.state k R v.1) :=
    ⟨hs.g.comp measurable_fst,hs.r.comp measurable_fst⟩
  have he : MeasurableSet {ω | B.safe i C a R (T.state k R ω)} :=
    (B.view i a R).test_variable _ _ _ _ hs
  exact (B.view i a R).measurable _ h _ (p := fun v => B.safe i C a R (T.state k R v.1) ∧ True)
    ((he.inter (formula_const True)).preimage measurable_fst) measurable_snd

theorem reads (C : ℝ) (a : B.Item i) (k : ℕ) (ω : Sample d m) :
    Step C (level g j m) (B.kind i a) (T.U.order.rem k ω.1) (T.read C a k ω) :=
  (B.view i a (T.remaining k ω)).screened _ _
    (pull _ (charge S)) (pull _ (dual S (level g j m)))
    (T.state k _ ω) (ordinarySite S) (fun _ => True) _

/-- All the parameters which need to be checked before invoking the
probabilistic concentration bound. They are independent of the sample. -/
structure Ready (C : ℝ) (n : ℕ) : Prop where
  start : startDepth g ≤ j
  stop : j ≤ m
  rate : n ≤ j+1
  room : 10 * H ≤ C
  positive : 0 < T.U.order.sites.card

variable {A : Set (Sample d m)}

def score (h : T.Ready C n) (ha : MeasurableSet[T.history 0] A) :
    LaterScore W (2*d) C g n m A ∅ where
  j := j
  start := h.start
  stop := h.stop
  rate := h.rate
  v := T.v
  f := T.f
  mode := T.mode
  N := Fintype.card ↥S
  slots := T.U
  active := T.active
  readsReal := fun _ h => h
  variance := T.variance
  retained := ha
  run := fun _ _ => true
  drive := fun _ _ => measurable_const
  s := Fintype.card (B.Item i)
  dim := fun a => B.dim i (B.index i a)
  kind := fun a => B.kind i (B.index i a)
  eval := fun a => T.read C (B.index i a)
  measurable := fun a => T.read_known C (B.index i a)
  hermitian := fun a k ω x z => (B.view i (B.index i a) (T.remaining k ω)).hermitian
    _ (T.state k _ ω) (ordinarySite S x) _ z
  positive := h.positive
  size := by
    rw [T.size]
    exact (B.sizes i).1.trans (mul_le_mul_of_nonneg_right
      (show H ≤ C by linarith [B.large,h.room]) (Real.rpow_nonneg B.positive.le _))
  dimensions := (B.total i).trans
    (mul_le_mul_of_nonneg_right h.room (Real.rpow_nonneg B.positive.le _))
  reads := fun a k _ ω _ => T.reads C (B.index i a) k ω
  detects := fun _ h => False.elim h.2

def sample (C : ℝ) (a : B.Item i) (k : ℕ) (ω : Sample d m) :=
  T.read C a k ω (T.U.order.nextSite k ω.1) (T.scalar k ω)

theorem score_increment (h : T.Ready C n) (ha : MeasurableSet[T.history 0] A)
    (a : Fin (Fintype.card (B.Item i))) (ω : Sample d m) (k : ℕ) :
    (T.score h ha).increment a (k+1) ω =
      if k < (B.slots i).card then T.sample C (B.index i a) k ω else 0 := by
  unfold LaterScore.increment
  simp only [score,AndersonAC.AgentS45.rawOf, T.size, and_true]
  rfl

theorem partial_bound (h : T.Ready C n) (ha : MeasurableSet[T.history 0] A)
    {ω : Sample d m} (hp : ω ∉ (T.score h ha).crossing)
    (a : B.Item i) (K : ℕ) (hk : K ≤ (B.slots i).card) :
    ‖∑ k ∈ Finset.range K, T.sample C a k ω‖ ≤ monitorBudget (level g j m) (B.kind i a) := by
  obtain ⟨a,rfl⟩ := (B.index i).surjective a
  have he : partialSum ((T.score h ha).increment a) K ω =
      ∑ k ∈ Finset.range K, T.sample C (B.index i a) k ω := by
    refine Finset.sum_congr rfl fun k hmem => ?_
    rw [T.score_increment h ha,ite_eq_left ((Finset.mem_range.mp hmem).trans_le hk)]
  rw [← he]
  exact le_of_not_gt fun h' => hp ⟨a,K,h'⟩

end Play
end Anderson.Scheduling.Schedule.Replay.StageBoxes
