module

public import General.PreScore

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A triangular array of score processes has a unique consistent run.
After n iterations the first n coordinates are independent of the seed. -/
noncomputable section
namespace Anderson.Scheduling
open Split MeasureTheory
open scoped Classical

variable {I : Type} {X : I → Type}
variable (pos : I → ℕ) (F : (∀ i, X i) → ∀ i, X i)

def Causal : Prop :=
  ∀ x y i, (∀ a, pos a < pos i → x a = y a) → F x i = F y i

theorem Causal.stable {pos : I → ℕ} {F : (∀ i, X i) → ∀ i, X i}
    (h : Causal pos F) (x y : ∀ i, X i) (n : ℕ) :
    ∀ i, pos i < n → (F^[n] x) i = (F^[n] y) i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h _ _ i fun a ha => ih _ (by omega)

theorem Causal.unique {pos : I → ℕ} {F : (∀ i, X i) → ∀ i, X i}
    (h : Causal pos F) (x y : ∀ i, X i) (hx : F x = x) (hy : F y = y) : x = y := by
  funext i
  have he := h.stable x y (pos i+1) i (Nat.lt_succ_self _)
  rw [Function.iterate_fixed hx,Function.iterate_fixed hy] at he
  exact he

theorem Causal.exists_fixed {pos : I → ℕ} {F : (∀ i, X i) → ∀ i, X i}
    (h : Causal pos F) (seed : ∀ i, X i) (N : ℕ) (hN : ∀ i, pos i < N) :
    ∃! x, F x = x := by
  let x := F^[N] seed
  have hx : F x = x := by
    funext i
    exact (congrFun (Function.iterate_succ_apply' F N seed).symm i).trans
      (h.stable (F seed) seed N i (hN i))
  exact ⟨x,hx,fun y hy => h.unique y x hy hx⟩

variable {d m : ℕ} {g C : ℝ}

def PreScore.start (j : Block d m g) (hc : 0 ≤ C) : PreScore j C where
  s := 0
  dim := Fin.elim0
  kind := Fin.elim0
  run := fun _ _ => false
  eval := fun i => Fin.elim0 i
  drive := by
    intro k _
    letI : MeasurableSpace (Sample d m) := atSlot j k
    letI : MeasurableSpace Bool := ⊤
    exact measurable_const
  measurable := fun i => Fin.elim0 i
  hermitian := fun i => Fin.elim0 i
  dimensions := by simp; positivity
  run_local := fun _ _ _ _ _ => rfl
  eval_local := fun i => Fin.elim0 i

end Anderson.Scheduling
