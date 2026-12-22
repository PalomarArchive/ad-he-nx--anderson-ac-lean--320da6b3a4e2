module

public import General.ConcreteLayoutPass
public import General.ConcreteContinuationRead
public import General.PortCover

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The five families of readings on an active tile. The J and L channels
use the coordinates of the physical cover. Lag and total fourth rows are
read at each buffered site, together with a second fourth row on just the
reserve columns. All five are taken along one and the same permutation.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {d m j : ℕ} {g H : ℝ} {S : Finset (Torus d m)}
variable (B : StageBoxes d m j g H S) (i : Fin B.cover.count)

abbrev Item := Unit ⊕ Unit ⊕ (B.cover.inner i) ⊕ (B.cover.inner i) ⊕ (B.cover.inner i)

def dim : B.Item i → ℕ
  | .inl _ => Fintype.card ((B.cover.inner i) ⊕ (B.cover.inner i))
  | .inr (.inl _) => Fintype.card (Fin (B.cover.dim i) ⊕ Fin (B.cover.dim i))
  | .inr (.inr _) => 2

def kind : B.Item i → MonitorKind
  | .inl _ => .matrix
  | .inr (.inl _) => .matrix
  | .inr (.inr (.inl _)) => .lag
  | .inr (.inr (.inr _)) => .row

def item : ∀ a : B.Item i, Instrument (↥S × Bool) (B.cover.dim i) (B.dim i a) (B.kind i a)
  | .inl _ => .kernel (B.cover.inner i) (Fintype.equivFin _).toEmbedding
  | .inr (.inl _) => .laplace (Fintype.equivFin _).toEmbedding
  | .inr (.inr (.inl x)) => .lag x.val (Function.Embedding.refl _)
  | .inr (.inr (.inr (.inl x))) => .row x.val (Function.Embedding.refl _)
  | .inr (.inr (.inr (.inr x))) => .row x.val (Function.Embedding.refl _)

def cols : B.Item i → Finset (↥S × Bool)
  | .inr (.inr (.inr (.inr _))) => SplitSweep.ports ∅
  | _ => Finset.univ

def index := (Fintype.equivFin (B.Item i)).symm

theorem total : (∑ a, (B.dim i (B.index i a) : ℝ)) ≤
    10 * H * power (level g j m) (-6 * ((2*d : ℕ):ℝ)) := by
  rw [Equiv.sum_comp (B.index i) (fun a => (B.dim i a : ℝ))]
  simp only [Item,Fintype.sum_sum_type,dim]
  have hi : ((B.cover.inner i).card : ℝ) ≤ B.cover.dim i := Nat.cast_le.mpr (B.inner_count i)
  simpa [Fintype.card_sum] using (show
      ((B.cover.inner i).card : ℝ) + (B.cover.inner i).card +
      ((B.cover.dim i : ℝ) + B.cover.dim i + ((B.cover.inner i).card * 2 +
        ((B.cover.inner i).card * 2 + (B.cover.inner i).card * 2))) ≤
      10 * H * power (level g j m) (-6 * ((2*d : ℕ):ℝ)) by
    linarith [(B.sizes i).2])

theorem readout (J : CMat (↥S × Bool)) (M : RMat (↥S × Bool)) (u : ↥S × Bool → ℂ)
    (R : Finset (↥S × Bool) → ↥S × Bool → ℝ)
    (h : ∀ a, ‖(B.item i a).observe (B.cover.coords i).B (J,M,u,R (B.cols i a))‖ ≤
      monitorBudget (level g j m) (B.kind i a)) :
    localBudget B.cover i J M u (R Finset.univ) (R (SplitSweep.ports ∅)) := by
  rw [localBudget,PortCover.mask_read]
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    exact (Instrument.lag_norm (B.cover.coords i).B (J,M,u,R Finset.univ)
      x (Function.Embedding.refl _)).symm.trans_le (h (.inr (.inr (.inl ⟨x,hx⟩))))
  · intro x hx
    exact ⟨(Instrument.row_norm (B.cover.coords i).B (J,M,u,R Finset.univ)
      x (Function.Embedding.refl _)).symm.trans_le (h (.inr (.inr (.inr (.inl ⟨x,hx⟩))))),
      (Instrument.row_norm (B.cover.coords i).B (J,M,u,R (SplitSweep.ports ∅))
      x (Function.Embedding.refl _)).symm.trans_le (h (.inr (.inr (.inr (.inr ⟨x,hx⟩)))))⟩
  · exact (Instrument.kernel_norm (B.cover.coords i).B (J,M,u,R Finset.univ)
      (B.cover.inner i) (Fintype.equivFin _).toEmbedding).symm.trans_le (h (.inl ()))
  · exact (Instrument.laplace_norm (B.cover.coords i).B (J,M,u,R Finset.univ)
      (Fintype.equivFin _).toEmbedding).symm.trans_le (h (.inr (.inl ())))

variable (L : TileList B.slots) (D : SplitSweep ↥S)

def physical (a : B.Item i) (r : ℕ) :=
  (B.item i a).observe (B.cover.coords i).B
    (readStep (D.chain L.sequence L.length) D.t D.ref (B.cols i a) (L.time i r))

def accepted : Prop :=
  ∀ a, ∀ k ≤ (B.slots i).card, ‖∑ r ∈ Finset.range k, B.physical i L D a r‖ ≤
    monitorBudget (level g j m) (B.kind i a)

theorem measured (h : ∀ i, B.accepted i L D) : B.fiveTests L D := by
  intro i k hk
  let q := D.chain L.sequence L.length
  refine B.readout i _ _ _ (fun C => ∑ r ∈ Finset.range k, q.stepRow D.t D.ref C (L.time i r)) ?_
  intro a
  have hh := h i a k hk
  rw [(B.item i a).observe_steps (B.cover.coords i).B (Finset.range k) q D.t D.ref
    (B.cols i a) (L.time i) (B.physical i L D a) (fun _ _ => rfl)] at hh
  exact hh

theorem transferred (ht : D.t = level g j m) (h : ∀ i, B.accepted i L D) :
    ∀ n ≤ L.length, FormChecked B.cover D.ref (SplitSweep.ports ∅) (D.chain L.sequence n) :=
  B.formChecked L D ht (B.measured L D h)

end Anderson.Scheduling.Schedule.Replay.StageBoxes
