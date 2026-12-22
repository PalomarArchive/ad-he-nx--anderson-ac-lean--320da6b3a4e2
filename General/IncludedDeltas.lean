module

public import General.Correspondence
public import General.Included

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The four statistics in the numerical tests are exactly the records
restricted to the slot sets used by the local-to-global transfer. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson AndersonAC AndersonAC.S45
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} (T : ∀ a : Block d m g, PreScore a C)
variable (ω : Sample d m) (D : Data (Torus d m)) (j : Block d m g) (n : ℕ)

theorem sum_entries {I : Type} [Fintype I] [DecidableEq I] (D : Data I) (σ : ℕ → Option I)
    (N : ℕ) (K : Finset ℕ) :
    let q := D.chain σ N
    ∑ k ∈ K, D.entry σ k =
    (q.Jrecord D.t D.r K,q.Lrecord D.t D.r K,q.lagRecord D.t D.r K,
       q.rowRecord D.t D.r Finset.univ K) := by
  dsimp only
  induction K using Finset.induction_on with
  | empty =>
    simp only [S45.Sequence.Jrecord,S45.Sequence.Lrecord,S45.Sequence.lagRecord,
      S45.Sequence.rowRecord,Finset.sum_empty]
    rfl
  | @insert a K ha ih =>
    rw [Finset.sum_insert ha,ih]
    simp only [S45.Sequence.Jrecord,S45.Sequence.Lrecord,S45.Sequence.lagRecord,
      S45.Sequence.rowRecord,Finset.sum_insert ha]
    rfl

theorem included_deltas :
    let q := D.chain (actual T ω) n
    let K := included j n
    Deltas T ω D j (lengthAt j n) =
    (q.Jrecord D.t D.r K,q.Lrecord D.t D.r K,q.lagRecord D.t D.r K,
       q.rowRecord D.t D.r Finset.univ K) := by
  have he := sum_entries D (actual T ω) n (included j n)
  rw [included,Finset.sum_map] at he
  exact he

theorem included_bounds (M : ∀ j : Block d m g, Design j C)
    (ht : 0 ≤ initial g m) (h : Checks T ω D M n) :
    (M j).bounds (Deltas T ω D j (lengthAt j n)) := by
  by_cases hn : width d g * number j ≤ n
  · exact h j _ (min_le_left _ _) (by unfold offset lengthAt; omega)
  · have he : lengthAt j n = 0 := by unfold lengthAt; omega
    rw [he,Deltas,Finset.range_zero,Finset.sum_empty]
    exact (M j).bounds_zero ht

theorem empty_reserve {I : Type} [Fintype I] [DecidableEq I] (q : S45.Sequence I)
    (t : ℝ) (r : I → ℂ) (K : Finset ℕ) (i : I) : q.rowRecord t r ∅ K i = 0 := by
  simp [S45.Sequence.rowRecord,S45.Sequence.stepRow,Finset.sum_apply]

end Anderson.Scheduling
