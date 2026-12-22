module

public import General.JTable

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Full row and restricted-column proxies. The cost before normalizing
is at most an explicit polynomial of degree eight in the envelope. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open MeasureTheory S45 Matrix
open scoped Matrix.Norms.L2Operator

def rowStackCost (A G : ℝ) :=
  4 * (16 * G ^ 2 * A + 36 * G ^ 4 + 16 * G ^ 6 * A + G ^ 8)

variable {P : Type} [Fintype P] [DecidableEq P]
variable {C A t L v : ℝ} {Λ W : Form P} {s : State P}
variable (h : Inputs C A t L v s Λ W)
include h

theorem Inputs.row_stack (S cols : Finset P) (z : P → ℝ)
    (hz : ∀ x ∈ S, |z x| ≤ L * Real.sqrt v) (i : P) :
    (∑ x ∈ S, |fourthProxy t s cols i x (z x)| ^ 2) ≤
      rowStackCost A (envelope C A * L) * power t kappa * rowCap t ^ 2 := by
  let G := envelope C A * L
  have ht := h.pre.scale.1
  have ht1 := h.pre.scale.2.le
  have ha := h.positive
  have hg : 0 < G := h.env_pos
  have hrowsq : ∀ r, (∑ j, s.F t r j ^ 2) ≤ rowCap t := by
    intro r
    have hh : (∑ j, ‖s.h t r j‖ ^ 4) ≤ rowCap t := h.pre.row_cap r
    simpa only [State.F, entryAbsSquare, ← pow_mul] using hh
  have hs := fourthProxy_square_stack_of_matrix_bounds t s cols S i z G (rowCap t) A
    (A * power t kappa * rowCap t) hg.le h.pre.symmetric
    (fun x hx => (h.pathwise x (hz x hx)).2) hrowsq (fun r => (h.rows.1 r).2.2.1)
    (h.rows.2.2 i)
  have hh : 0 ≤ rowCap t := Real.rpow_nonneg ht.le _
  have hk : rowCap t ≤ power t kappa :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num [kappa,delta])
  have hu : power t kappa ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num [kappa,delta])
  have hh2 : rowCap t ^ 2 ≤ power t kappa :=
    (show rowCap t ^ 2 ≤ rowCap t by nlinarith [hk.trans hu]).trans hk
  have hh3 : rowCap t ^ 3 ≤ power t kappa * rowCap t ^ 2 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have hh4 : rowCap t ^ 4 ≤ power t kappa * rowCap t ^ 2 := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right hh2 (sq_nonneg _)
  refine hs.trans ?_
  calc
    _ ≤ 4 * (16 * G ^ 2 * rowCap t * (A * power t kappa * rowCap t) +
        36 * G ^ 4 * (power t kappa * rowCap t ^ 2) +
        16 * G ^ 6 * A * (power t kappa * rowCap t ^ 2) +
        G ^ 8 * (power t kappa * rowCap t ^ 2)) := by gcongr
    _ = _ := by unfold rowStackCost; dsimp [G]; ring

end AndersonAC.AgentS45.Logarithmic
