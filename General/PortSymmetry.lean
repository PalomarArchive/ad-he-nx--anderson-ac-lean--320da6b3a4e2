module

public import General.DualTransport

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Symmetry and zero row sums for the physical one-port corrections.
Both properties persist under the ambient zero extension. -/
noncomputable section
namespace Anderson.Sweep.Data
open Matrix AndersonAC AndersonAC.S45 AndersonAC.AgentS45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] (D : Data I)

theorem port_step {σ : ℕ → Option I} {n : ℕ} (hf : FreshOrder σ n) {k : ℕ} (hk : k < n) :
    let M := (D.chain σ n).stepL D.t D.r k
    M.IsSymm ∧ M *ᵥ (fun _ => 1) = 0 := by
  exact AgentS45.stepLLaplacian_proof I (D.chain σ n) D.t D.r
    (D.valid_chain hf) (fun j _ => D.symm (kept σ j)) k hk

theorem different_pivots {σ : ℕ → Option I} {n : ℕ} (hf : FreshOrder σ n)
    {k l : ℕ} (hk : k < n) (hl : l < n) {x : I} (hx : σ k = some x) (hy : σ l = some x) :
    k = l := by
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (hf l hl _ hy _ h hx)
  · exact h
  · exact False.elim (hf k hk _ hx _ h hy)

end Anderson.Sweep.Data
