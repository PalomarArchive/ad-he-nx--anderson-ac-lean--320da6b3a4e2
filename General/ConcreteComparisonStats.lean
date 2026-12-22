module

public import General.RecordCap
public import General.ConcreteComparisonSchur
public import General.ConcreteComparisonReset

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Preserve the margins in the original Fourier estimate through the actual
recorded sequence. The cumulative row budget is only 1/4 of the cap and
the free row spends 1/10. This leaves enough room for the first reset.
-/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

structure Margins (s : S45.State I) (t : ℝ) : Prop where
  kernel : ‖s.K t‖ ≤ 1 / 10
  rows : ∀ i, s.fourthRow t Finset.univ i ≤ (1 / 10) * rowCap t

variable {D : Data I} {σ : ℕ → Option I} {n : ℕ}

theorem rows_after (hf : FreshOrder σ n) (h₀ : D.Ready) (hr : D.Recorded σ n)
    (h : Margins D.initialState D.t) :
    ∀ i : kept σ n, ((D.live (kept σ n)).state D.r).fourthRow D.t Finset.univ i ≤
      (1 / 2) * rowCap D.t := by
  let q := D.chain σ n
  have hh := AgentS45.scalar_records_proof q D.t D.r Finset.univ D.ht (D.valid_chain hf)
    (fun i _ => D.starting_lag h₀ i)
  intro i
  have hu := (hh i.val i.property).2
  have he : (q.state 0).live = Finset.univ := rfl
  rw [he, Finset.univ_inter, Finset.univ_inter] at hu
  have hb : 0 ≤ rowCap D.t := Real.rpow_nonneg D.ht.le _
  refine (D.rows_on_live (q.state q.length) i).le.trans ?_
  refine hu.trans ?_
  exact (add_le_add (h.rows i.val)
    (mul_le_mul_of_nonneg_left (hr.2.2.2 i.val) hb)).trans (by linarith)

theorem eligible {A B C : ℝ} (hA : 1 ≤ A) (hC : A ≤ C)
    (ht : Small C B D.t) (hf : FreshOrder σ n) (h₀ : D.Ready) (hr : D.Recorded σ n)
    (h : Margins D.initialState D.t)
    (hb : ∀ i, ‖D.r i‖ ≤ A ∧ 1 / A ≤ (D.r i).im)
    (hd : ∀ i : kept σ n, ‖((D.live (kept σ n)).state D.r).g i i - D.r i.val‖ ≤
      10 * A^3 * power D.t beta)
    (hk : ‖((D.live (kept σ n)).state D.r).K D.t‖ ≤
      ‖D.initialState.K D.t‖ + power D.t (S45.delta / 10))
    (hP : rowNorm (((D.live (kept σ n)).state D.r).P D.t) ≤ 4 * C * logFactor D.t) :
    Eligible (D.partialSchur (kept σ n)) ((D.live (kept σ n)).state D.r) C D.t := by
  have hp := zero_lt_one.trans_le hA
  refine ⟨D.partialSchur_real _, D.partialSchur_inverse _, ?_, ?_, ?_,
    rows_after hf h₀ hr h, hP⟩
  · intro i
    exact ⟨(hb i.val).1.trans hC, (one_div_le_one_div_of_le hp hC).trans (hb i.val).2⟩
  · intro i
    refine (hd i).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg D.ht.le _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hC _) (by norm_num)
  · exact hk.trans ((add_le_add h.kernel ht.increment).trans (by norm_num))

end Anderson.Scheduling.Recenter

