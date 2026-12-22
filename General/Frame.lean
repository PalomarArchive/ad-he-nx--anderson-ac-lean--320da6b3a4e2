module

public import General.Design
public import General.InstrumentNorm

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Four tile tests, with one lag and one row channel for each inner
site. The two operator channels have sizes twice the inner dimension
and twice the number of extension coordinates respectively. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson AndersonAC AndersonAC.S45
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} {j : Block d m g}

structure Frame (j : Block d m g) (C : ℝ) where
  Q : Finset (Torus d m)
  n : ℕ
  B : Matrix (Torus d m) (Fin n) ℝ
  A : ∀ L : Finset (Torus d m), Form L
  size : 6 * (Q.card : ℝ) + 2 * n ≤ C * (width d g : ℝ)

namespace Frame
variable (F : Frame j C)

abbrev Item := Unit ⊕ Unit ⊕ F.Q ⊕ F.Q

def dim : F.Item → ℕ
  | .inl _ => Fintype.card (F.Q ⊕ F.Q)
  | .inr (.inl _) => Fintype.card (Fin F.n ⊕ Fin F.n)
  | .inr (.inr _) => 2

def kind : F.Item → MonitorKind
  | .inl _ => .matrix
  | .inr (.inl _) => .matrix
  | .inr (.inr (.inl _)) => .lag
  | .inr (.inr (.inr _)) => .row

def item : ∀ i : F.Item, Instrument (Torus d m) F.n (F.dim i) (F.kind i)
  | .inl _ => .kernel F.Q (Fintype.equivFin _).toEmbedding
  | .inr (.inl _) => .laplace (Fintype.equivFin _).toEmbedding
  | .inr (.inr (.inl w)) => .lag w.val (Function.Embedding.refl _)
  | .inr (.inr (.inr w)) => .row w.val (Function.Embedding.refl _)

def index := (Fintype.equivFin F.Item).symm

theorem total : (∑ i, (F.dim (F.index i) : ℝ)) ≤ C * (width d g : ℝ) := by
  rw [Equiv.sum_comp F.index (fun i => (F.dim i : ℝ))]
  simp only [Item,Fintype.sum_sum_type,dim]
  simpa [Fintype.card_sum] using (show
      (F.Q.card : ℝ) + F.Q.card + ((F.n : ℝ) + F.n + (F.Q.card * 2 + F.Q.card * 2))
      ≤ C * (width d g : ℝ) by linarith [F.size])

def design : Design j C where
  s := Fintype.card F.Item
  dim := fun i => F.dim (F.index i)
  kind := fun i => F.kind (F.index i)
  dimensions := F.total
  n := F.n
  B := F.B
  A := F.A
  instrument := fun i => F.item (F.index i)

def localBounds (u : Packet (Torus d m)) : Prop :=
  ‖S45.restrict u.1 F.Q‖ ≤ monitorBudget (initial g m) .matrix ∧
  ‖pullback F.B u.2.1‖ ≤ monitorBudget (initial g m) .matrix ∧
  (∀ w ∈ F.Q, ‖u.2.2.1 w‖ ≤ monitorBudget (initial g m) .lag) ∧
  ∀ w ∈ F.Q, |u.2.2.2 w| ≤ monitorBudget (initial g m) .row

theorem readout {u : Packet (Torus d m)} (h : F.design.bounds u) : F.localBounds u := by
  have H (a : F.Item) : ‖(F.item a).observe F.B u‖ ≤ monitorBudget (initial g m) (F.kind a) := by
    obtain ⟨i,rfl⟩ := F.index.surjective a
    exact h i
  refine ⟨?_,?_,?_,?_⟩
  · rw [← Instrument.kernel_norm F.B u F.Q (Fintype.equivFin _).toEmbedding]
    exact H (.inl ())
  · rw [← Instrument.laplace_norm F.B u (Fintype.equivFin _).toEmbedding]
    exact H (.inr (.inl ()))
  · intro w hw
    rw [← Instrument.lag_norm F.B u w (Function.Embedding.refl _)]
    exact H (.inr (.inr (.inl ⟨w,hw⟩)))
  · intro w hw
    rw [← Instrument.row_norm F.B u w (Function.Embedding.refl _)]
    exact H (.inr (.inr (.inr ⟨w,hw⟩)))

end Frame
end Anderson.Scheduling
