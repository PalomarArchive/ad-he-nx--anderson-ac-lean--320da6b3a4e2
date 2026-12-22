module

public import General.PortStart
public import General.ConditionParts

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A later trial on a fixed discrete branch. The slot law, variance
choice and conditional scalar bounds are consequences of the scheduled
operation and of the retained information. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set Seeds AndersonAC AndersonAC.S45
open AndersonAC.Monitor AndersonAC.AgentS45 OAI.Anderson
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {P : Law} {d m D n : ℕ} {C g : ℝ} (W : Split P (rarity d))

structure LaterScore (D : ℕ) (C g : ℝ) (n m : ℕ) (A F : Set (Sample d m)) where
  j : ℕ
  start : startDepth g ≤ j
  stop : j ≤ m
  rate : n ≤ j+1
  v : ℝ
  f : Stream → ℝ
  mode : Read W g m j v f
  N : ℕ
  [nonempty : NeZero N]
  slots : Ports (Fin N) (Torus d m)
  active : Fin N → Bool
  readsReal : ∀ i, active i = true → slots.physical i = true
  variance : ∀ i, active i = false → v = level g j m
  retained : MeasurableSet[slots.history (j-startDepth g) 0] A
  run : ℕ → Sample d m → Bool
  drive : ∀ k < slots.order.sites.card, @Measurable _ Bool (slots.history (j-startDepth g) k) ⊤ (run k)
  s : ℕ
  dim : Fin s → ℕ
  kind : Fin s → MonitorKind
  eval : ∀ i : Fin s, ℕ → Sample d m → Fin N → ℝ → CMat (Fin (dim i))
  measurable : ∀ i k x, @StronglyMeasurable ((Sample d m) × ℝ) (CMat (Fin (dim i))) _
    ((slots.history (j-startDepth g) k).prod (borel ℝ)) (fun a => eval i k a.1 x a.2)
  hermitian : ∀ i k ω x z, (eval i k ω x z).IsHermitian
  positive : 0 < slots.order.sites.card
  size : (slots.order.sites.card : ℝ) ≤ C * power (level g j m) (-6 * (D : ℝ))
  dimensions : (∑ i, (dim i : ℝ)) ≤ C * power (level g j m) (-6 * (D : ℝ))
  reads : ∀ i k, k < slots.order.sites.card → ∀ ω, run k ω = true →
    Step C (level g j m) (kind i) (slots.order.rem k ω.1) (eval i k ω)
  detects : ∀ ω ∈ A ∩ F, ∃ i K, monitorBudget (level g j m) (kind i) <
    ‖partialSum (rawOf (M := slots.order.sites.card) run (fun k ω => slots.order.nextSite k ω.1)
      (slots.input active f v) eval i) K ω‖

variable {W} {A F : Set (Sample d m)}

theorem Read.variance {j : ℕ} {v : ℝ} {f : Stream → ℝ} (h : Read W g m j v f)
    (hj : startDepth g ≤ j) :
    v = level g j m ∨ (2*j ≤ m ∧ v = residual g (j-startDepth g)) := by
  cases h with
  | ordinary j => exact Or.inl rfl
  | clearing j h => exact Or.inr ⟨h,rfl⟩
  | last =>
    left
    rw [level,height_eq hj,two_mul]

theorem LaterScore.swept (T : LaterScore W D C g n m A F) :
    W.Swept (ranks capacity) D C g n A F := by
  right
  intro hp
  letI : NeZero T.N := T.nonempty
  let R : W.Stopped (ranks capacity) A F g T.v C T.j m D :=
    { n := T.N
      M := T.slots.order.sites.card
      s := T.s
      T := T.slots.protocol T.mode T.active T.readsReal T.variance T.retained hp T.run T.drive
      kind := T.kind
      dim := T.dim
      eval := T.eval
      measurable := T.measurable
      hermitian := T.hermitian
      positive := T.positive
      size := T.size
      dimensions := T.dimensions
      detects := T.detects }
  exact ⟨T.j,T.start,T.stop,T.rate,T.v,R,T.mode.variance T.start,T.reads⟩

end Anderson.Scheduling
