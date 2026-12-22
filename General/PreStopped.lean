module

public import General.PreScore

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The stopped monitor rooted at a preliminary block. It uses the
actual random permutation and the installed candidate value at the
chosen site. The bound depends on the tile, not the torus cardinality. -/
noncomputable section
namespace Anderson.Scheduling.PreScore
open MeasureTheory Scales Split AndersonAC.S45 AndersonAC.AgentS45 Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} {j : Block d m g} (T : PreScore j C)
variable {P : Law} {p : ℝ} (W : Split P p)

def stopped (hC : 1 ≤ C) (hg : 0 < g) (hs : g ≤ 1) (hn : 1 ≤ startDepth g)
    (hm : startDepth g ≤ m) {A : Set (Sample d m)}
    (hA : MeasurableSet[blocks d m g (number j)] A)
    (hp : 0 < (W.random (ranks capacity) _).real A) :
    W.Stopped (ranks capacity) A T.crossing g (g^2) C (startDepth g) m (2*d) where
  n := Fintype.card (OAI.Anderson.Torus d m)
  M := (tileOrder j).sites.card
  s := T.s
  T := (tileOrder j).tagProtocol (location d m).toEmbedding W
    (previous_known j hA) hp g m T.run T.drive
  kind := T.kind
  dim := T.dim
  eval := T.eval
  measurable := T.measurable
  hermitian := T.hermitian
  positive := by rw [tileOrder_size j hm]; exact width_pos _ _
  size := size_control hC hg hs hn hm j
  dimensions := T.dimensions.trans (mul_le_mul_of_nonneg_left (size_rate hg hs hn hm)
    (zero_le_one.trans hC))
  detects := by
    intro ω hω
    rw [level_start]
    exact hω.2

end Anderson.Scheduling.PreScore
