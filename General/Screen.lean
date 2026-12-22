module

public import General.ChannelMeas
public import General.VisibleTests
public import General.StepWitness

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A deterministic choice of a matrix monitor at every possible live
set. The test only checks pointwise inequalities and the evaluator
reads the fresh scalar after the test has run. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory S45 Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P I : Type} [Fintype P] [DecidableEq P]
variable {D : ℕ} {kind : MonitorKind}

structure Screen (L : Finset P) (D : ℕ) (kind : MonitorKind) where
  n : ℕ
  cols : Finset L
  B : Matrix L (Fin n) ℝ
  A : Form L
  channel : Channel L (Fin n) D kind

namespace Screen
variable {L : Finset P} (M : Screen L D kind) (t C : ℝ) (Λ V : Form L)

def test (s : State L) : Prop :=
  Prestate t C Λ V s ∧ rowNorm (s.P t) ≤ C * logFactor t ∧
    (∀ x, qform (s.D t) x ≤ C * M.A x) ∧
    (∀ y, M.A (M.B *ᵥ y) ≤ C * l2sq y) ∧
     ∀ y, neutral y → l2sq (M.Bᵀ *ᵥ y) ≤ C * V y

theorem test_known {α : Type} [MeasurableSpace α] {s : α → State L}
    (hs : StateMeas s) {r : L → ℂ} (hr : ∀ a, (s a).r = r) :
    MeasurableSet {a | M.test t C Λ V (s a)} := by
  exact (hs.prestate t C Λ V hr).inter
    ((measurableSet_le (hs.row_norm t) measurable_const).inter
      (((form_upper_closed C M.A).measurableSet.preimage (hs.D t)).inter (formula_const _)))

def value (s : State L) (x : P) (enabled : Prop) (z : ℝ) : CMat (Fin D) :=
  if h : x ∈ L then
    if enabled then M.channel.read t s M.cols M.B ⟨x,h⟩ z else 0
  else 0

theorem hermitian (s : State L) (x : P) (p : Prop) (z : ℝ) :
    (M.value t s x p z).IsHermitian := by
  unfold value
  split
  · split
    · exact M.channel.hermitian _ _ _ _ _ _
    · exact Matrix.isHermitian_zero
  · exact Matrix.isHermitian_zero

theorem measurable {α : Type} [MeasurableSpace α] {s : α → State L}
    (hs : StateMeas s) (x : P) {p : α → Prop} (hp : MeasurableSet {a | p a})
    {ξ : α → ℝ} (hξ : Measurable ξ) :
    StronglyMeasurable fun a => M.value t (s a) x (p a) (ξ a) := by
  unfold value
  by_cases hx : x ∈ L
  · simp only [dif_pos hx]
    exact StronglyMeasurable.ite hp
      (M.channel.measurable hs t M.cols M.B ⟨x,hx⟩ hξ).stronglyMeasurable
      stronglyMeasurable_const
  · simp only [dif_neg hx]
    exact stronglyMeasurable_const

theorem step (s : State L) (h : M.test t C Λ V s)
    (e : I ≃ P) (p : I → Prop) (R : Finset I) :
    Step C t kind R (fun i => M.value t s (e i) (p i)) := by
  let S := R.filter (fun i => e i ∈ L ∧ p i)
  have he (i : I) (hi : i ∈ S) : e i ∈ L := (Finset.mem_filter.mp hi).2.1
  by_cases hn : S.Nonempty
  · obtain ⟨i₀,hi₀⟩ := hn
    let x₀ : L := ⟨e i₀,he _ hi₀⟩
    let emb : I → L := fun i => if hx : e i ∈ L then ⟨e i,hx⟩ else x₀
    refine Step.ofState P (Fin M.n) S (Finset.filter_subset _ _) L s Λ V M.A M.cols M.B
      emb (fun x => e.symm x.val) M.channel ?_ ?_ ?_ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    · intro i hi hnot z
      by_cases hx : e i ∈ L
      · have hp : ¬p i := fun hh => hnot (Finset.mem_filter.mpr ⟨hi,hx,hh⟩)
        simp [value,hx,hp]
      · simp [value,hx]
    · intro i hi
      simp [emb,he _ hi]
    · intro i hi z
      simp [emb,value,he _ hi,(Finset.mem_filter.mp hi).2.2]
  · apply Step.off
    intro i hi z
    by_cases hx : e i ∈ L
    · have hp : ¬p i := fun hh => hn ⟨i,Finset.mem_filter.mpr ⟨hi,hx,hh⟩⟩
      simp [value,hx,hp]
    · simp [value,hx]

end Screen
end AndersonAC.Monitor
