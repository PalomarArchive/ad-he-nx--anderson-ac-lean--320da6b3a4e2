module

public import General.PanelPast

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Running the preliminary sweep. Its score process is obtained after
a finite number of rounds, one for each tile. Uniqueness ensures the
initial, empty list of scores cannot affect any outcome. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45 AndersonAC.S78
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} (M : ∀ j : Block d m g, Panel j C)
variable (E : ℝ) (r : ℂ) (hm : startDepth g ≤ m) (hc : 0 ≤ C)

def advance (T : ∀ j : Block d m g, PreScore j C) (j : Block d m g) :=
  (M j).score T E r hm

theorem depends_earlier : Causal number (advance M E r hm) :=
  fun T U j h => (M j).same_score T U hm h E r

def execute : ∀ j : Block d m g, PreScore j C :=
  (advance M E r hm)^[Fintype.card (Block d m g)] (fun j => PreScore.start j hc)

theorem executes : advance M E r hm (execute M E r hm hc) = execute M E r hm hc := by
  let N := Fintype.card (Block d m g)
  let F := advance M E r hm
  let seed : ∀ j : Block d m g, PreScore j C := fun j => PreScore.start j hc
  change F (F^[N] seed) = F^[N] seed
  rw [← Function.iterate_succ_apply' F N seed, Function.iterate_succ_apply F N seed]
  funext j
  exact (depends_earlier M E r hm).stable _ _ N j (Fintype.equivFin _ j).isLt

theorem executes_at (j : Block d m g) :
    execute M E r hm hc j = (M j).score (execute M E r hm hc) E r hm :=
  congrFun (executes M E r hm hc).symm j

theorem executes_unique (T : ∀ j : Block d m g, PreScore j C)
    (hT : ∀ j, T j = (M j).score T E r hm) : T = execute M E r hm hc :=
  (depends_earlier M E r hm).unique T _ (funext fun j => (hT j).symm) (executes M E r hm hc)

theorem executed_admissible (j : Block d m g) :
    (execute M E r hm hc j).Admissible := by
  rw [executes_at]
  exact (M j).admissible _ _ _ _

theorem preliminary_screened {P : Law} (W : Split P (rarity d)) (hd : 1 ≤ d) (hC : 1 ≤ C) :
    ∃ c > 0, ∃ g₀ > 0, ∀ g, 0 < g → g < g₀ →
    ∀ m : ℕ, ∀ h : 4*startDepth g ≤ m, ∀ E r,
    ∀ (M : ∀ j : Block d m g, Panel j C) (j : Block d m g),
    ∀ A, MeasurableSet[blocks d m g (number j)] A →
    (W.random (ranks capacity) _).real
      (A ∩ (execute M E r (by omega) (zero_le_one.trans hC) j).rejected) ≤
      (W.random (ranks capacity) _).real A * birthBound c (startDepth g+1) := by
  obtain ⟨c,hc',u,hu,H⟩ := preliminary_bound W hd hC
  refine ⟨c,hc',u,hu,?_⟩
  intro g hg hs m h E r M j A hA
  exact H g hg hs m h j _ (executed_admissible _ _ _ _ _ _) A hA

end Anderson.Scheduling
