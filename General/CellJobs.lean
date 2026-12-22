module

public import General.Journal

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A job is given once on each countable branch. All further
conditioning on the retained flags follows by intersecting the branch
with the event, without changing its order or numerical monitor. -/
noncomputable section
namespace Anderson.Scheduling
open Split MeasureTheory Function Set

variable {P : Law} {d m D n : ℕ} {g H : ℝ} {W : Split P (rarity d)}
variable {A F : Set (Sample d m)}

namespace LaterScore
variable (T : LaterScore W D H g n m A F)

def entryInfo : MeasurableSpace (Sample d m) :=
  letI : NeZero T.N := T.nonempty
  T.slots.history (T.j - startDepth g) 0

def restrictTo {U : Set (Sample d m)} (hu : MeasurableSet[T.entryInfo] (A ∩ U)) :
    LaterScore W D H g n m (A ∩ U) F := by
  letI : NeZero T.N := T.nonempty
  exact {
    j := T.j
    start := T.start
    stop := T.stop
    rate := T.rate
    v := T.v
    f := T.f
    mode := T.mode
    N := T.N
    nonempty := T.nonempty
    slots := T.slots
    active := T.active
    readsReal := T.readsReal
    variance := T.variance
    retained := hu
    run := T.run
    drive := T.drive
    s := T.s
    dim := T.dim
    kind := T.kind
    eval := T.eval
    measurable := T.measurable
    hermitian := T.hermitian
    positive := T.positive
    size := T.size
    dimensions := T.dimensions
    reads := T.reads
    detects := fun ω h => T.detects ω ⟨h.1.1,h.2⟩ }

def refineOn {U : Set (Sample d m)} (hu : MeasurableSet[T.entryInfo] U) :
    LaterScore W D H g n m (A ∩ U) F := T.restrictTo (T.retained.inter hu)

end LaterScore

namespace Schedule.Journal
variable (J : Journal d m) (W : Split P (rarity d))

/-- It suffices to observe previous decisions on this branch. On another
branch the same site may already have been cleared. Its entire stream need
not be visible on entry to the current job. -/
theorem past_on_branch (g : ℝ) (i : ℕ) {M : MeasurableSpace (Sample d m)}
    {A : Set (Sample d m)} (ha : MeasurableSet[M] A)
    (ht : blocks d m g (count d m g) ≤ M)
    (hf : ∀ l < i, MeasurableSet[M] (A ∩ J.event (decode d m l)))
    {U : Set (Sample d m)} (hu : MeasurableSet[MeasurableSpace.generateFrom (J.seen g i)] U) :
    MeasurableSet[M] (A ∩ U) := by
  refine MeasurableSpace.generateFrom_induction (J.seen g i)
    (fun s _ => MeasurableSet[M] (A ∩ s)) ?_ ?_ ?_ ?_ U hu
  · intro s hs _
    rcases hs with hs|⟨l,hl,rfl⟩
    · exact ha.inter (ht _ hs)
    · exact hf l hl
  · rw [inter_empty]
    exact .empty
  · intro s _ h
    rw [show A ∩ sᶜ = A \ (A ∩ s) by ext; simp]
    exact ha.diff h
  · intro s _ hs
    rw [inter_iUnion]
    exact MeasurableSet.iUnion hs

def cells (g H : ℝ) (i : ℕ) : Prop :=
  let a := decode d m i
  ∃ (K : Type) (_ : Countable K) (R : K → Set (Sample d m)),
    (∀ k, MeasurableSet (R k)) ∧ Pairwise (Disjoint on R) ∧
    J.event a ⊆ ⋃ k, R k ∧
    ∀ k, 0 < (W.random (ranks capacity) _).real (R k) →
      ∃ T : LaterScore W (2*d) H g a.1.1 m (R k) (J.event a),
        blocks d m g (count d m g) ≤ T.entryInfo ∧
        ∀ l < i, MeasurableSet[T.entryInfo] (R k ∩ J.event (decode d m l))

theorem empty_cells (i : ℕ) (h : J.event (decode d m i) = ∅) : J.cells W g H i := by
  refine ⟨Empty,inferInstance,fun _ => ∅,fun k => Empty.elim k,
    fun k => Empty.elim k,?_,fun k => Empty.elim k⟩
  rw [h]
  exact empty_subset _

theorem jobs (h : ∀ i, J.cells W g H i) : Jobs W H g (J.process g) := by
  intro i U hu
  obtain ⟨K,hK,R,hR,hd,hcover,hcell⟩ := h i
  have hm := (J.process g).history.le i _ hu
  refine ⟨K,hK,fun k => R k ∩ U,fun k => (hR k).inter hm,?_,?_,?_,?_⟩
  · intro l k hlk
    exact (hd hlk).mono inter_subset_left inter_subset_left
  · exact iUnion_subset fun _ => inter_subset_right
  · intro ω hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hw.2)
    exact mem_iUnion.mpr ⟨k,⟨hk,hw.1⟩,hw.2⟩
  · intro k hp
    obtain ⟨T,ht,hf⟩ := hcell k (hp.trans_le (measureReal_mono inter_subset_left))
    exact ⟨T.restrictTo (J.past_on_branch g i T.retained ht hf hu)⟩

end Schedule.Journal
end Anderson.Scheduling
