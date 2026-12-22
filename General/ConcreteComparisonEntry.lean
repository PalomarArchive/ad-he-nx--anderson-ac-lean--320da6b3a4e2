module

public import General.ConcreteComparisonStats
public import General.ConcreteContinuationEntry
public import AndersonAC.AgentS78.Construction.StagePhaseRows

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The reset output is on the physical active block itself, with the
reference needed by the next split sweep. Both the K norm and the
fourth-power row bound have been restored to the entry thresholds.
-/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B t : ℝ} {M : CMat I} {s : S45.State I} {ζ : I → ℂ}

theorem Corrected.row_bound (h : Corrected M s ζ A B t) (hB : 0 < B)
    (ht : Small A B t) (hs : Eligible M s A t) (i : I) :
    (updated M (s.r + ζ) t).fourthRow t Finset.univ i ≤ rowCap t := by
  let H := (Real.sqrt t : ℂ) • S78.resetInverse M s.r t
  let H' := (Real.sqrt t : ℂ) • S78.resetInverse M (s.r + ζ) t
  have hr : S78.rowFour H i < 0.8 * t ^ (1 + S78.delta) := by
    unfold H
    rw [← hs.inverse]
    have hr' : S78.rowFour (s.h t) i ≤ (1/2) * t ^ (1 + S78.delta) := hs.rows i
    exact hr'.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (Real.rpow_pos_of_pos ht.positive _))
  exact AgentS78.rowFour_reset_le H H' i t B ‖ζ‖ ht.positive h.size hB.le hr
    (h.variation.2.2.2.1 i) ht.rows

theorem active_updated (X : CMat I) (L : Finset I) (r : L → ℂ) (t : ℝ) :
    activeState X L r t = updated (SolS78.activeSchur X L) r t := by
  have he : Matrix.diagonal (fun i : L => (t : ℂ) * r i) =
      (t : ℂ) • Matrix.diagonal r := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [activeState, he]
  rfl

theorem entry_after {X : CMat I} {L : Finset I} {s : S45.State L} {ζ : L → ℂ}
    (h : Corrected (SolS78.activeSchur X L) s ζ A B t) (hB : 0 < B)
    (ht : Small A B t) (hs : Eligible (SolS78.activeSchur X L) s A t) :
    Entry X L (s.r + ζ) t (2 * A) ∧
      ∀ i, (activeState X L (s.r + ζ) t).fourthRow t Finset.univ i ≤ rowCap t := by
  refine ⟨⟨h.broad, ?_, ?_⟩, ?_⟩
  · rw [active_updated]
    exact h.variation.1
  · rw [active_updated]
    exact h.kernel
  · rw [active_updated]
    exact h.row_bound hB ht hs

end Anderson.Scheduling.Recenter

