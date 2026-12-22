module

public import General.ConcreteTraceSplit
public import General.ConcreteContinuationReserve

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Sweeping ordinary ports while a reserve remains. The change in
fourth rows on the reserve uses the small power from the local tests,
so the next sweep has a strict margin. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

/-- Both full-row and reserve-row tests on an ordinary sweep. -/
def RowChecked (dist : I → I → ℝ) (H : ℝ) (σ : ℕ → Option I) (N : ℕ) :=
  ∀ k ≤ N, Checked D.t H (portDist dist) D.ref (D.chain σ k) ∧
    CheckedFor (ports ∅) D.t H (portDist dist) D.ref (D.chain σ k)

theorem reserve_of_local (d : ℕ) {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∃ c > (0:ℝ), ∃ t₀ > 0,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (D : SplitSweep I) (dist : I → I → ℝ),
    D.Physical C → D.t < t₀ → D.Start →
    (∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t) →
    (∀ i, |D.ξ i| ≤ R * logFactor D.t ^ 2 * Real.sqrt D.t) →
    ShellBounds d H (portDist dist) → D.Far dist H →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N → D.RowChecked dist H σ N →
    ∀ k ≤ N, D.Budget σ k ∧ D.ReserveBudget σ k (H+1) ∧
      TraceTails (D.chain σ k) D.t H c D.ref (ports ∅) (portDist dist) := by
  obtain ⟨B,hB,h⟩ := local_to_global d hC hR
  refine ⟨B,hB,?_⟩
  intro H hH
  obtain ⟨c,hc,t,ht,htr⟩ := h H hH
  obtain ⟨u,hu,hrows⟩ := row_transfer d H c (hB.trans hH) hc
  refine ⟨c,hc,min t u,lt_min ht hu,?_⟩
  intro I _ _ D dist hD hs h₀ hrow hξ hshell hfar σ N hf hloc k hk
  obtain ⟨ht',hu'⟩ := lt_min_iff.mp hs
  obtain ⟨hb,htails⟩ := htr I D dist hD ht' h₀ hrow hξ hshell hfar σ N hf
    (fun n hn => (hloc n hn).1) k hk
  have hfk : FreshOrder σ k := fun l hl => hf l (hl.trans_le hk)
  have hres := hrows _ D.t _ D.ref (D.chain σ k) (ports ∅) hD.ht hu' hshell
    (hD.valid_chain hfk) (D.unique_pivot hfk) (htails _) (hloc k hk).2
  exact ⟨hb.1,fun i => hres.2.2.2 (i,true),htails _⟩

end Anderson.Sweep.SplitSweep
