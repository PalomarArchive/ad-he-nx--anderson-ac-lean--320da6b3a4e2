module

public import General.ConcreteContinuationBootstrap

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial fourth-row reserve and propagation along a prefix of a split
sweep. The row test uses both sorts of ports, and is one-sided. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

theorem lifted_h (x y : I × Bool) :
    D.lifted.h D.t x y =
      (D.weight x.2 : ℂ) * D.weight y.2 * (D.base Finset.univ).h D.t x.1 y.1 := by
  simp only [State.h,Matrix.smul_apply,smul_eq_mul,D.lifted_entry]
  ring

theorem rows_on_live (R : Finset I) (i : (D.live R).live) :
    (D.current R).fourthRow D.t Finset.univ i =
    ∑ j ∈ (D.live R).live, ‖((D.live R).ambient D.ref).h D.t i j‖ ^ 4 := by
  unfold State.fourthRow
  rw [← Finset.sum_coe_sort (D.live R).live]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := i.property
  have hj := j.property
  simp only [State.h, LiveState.ambient, Matrix.smul_apply, smul_eq_mul, mask, pad,
    hi, hj, ↓reduceDIte, Subtype.coe_eta, LiveState.state, current]

namespace Physical
variable {D} {C : ℝ} (h : D.Physical C)
include h

theorem lifted_four (x y : I × Bool) :
    ‖D.lifted.h D.t x y‖ ^ 4 =
      D.share x.2 * D.share y.2 * ‖(D.base Finset.univ).h D.t x.1 y.1‖^4 := by
  rw [D.lifted_h,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ D.weight x.2 from Real.sqrt_nonneg _),
    abs_of_nonneg (show 0 ≤ D.weight y.2 from Real.sqrt_nonneg _),mul_pow,mul_pow,h.weight_four,h.weight_four]

theorem lifted_row (x : I × Bool) :
    D.lifted.fourthRow D.t Finset.univ x =
      D.share x.2 * (D.base Finset.univ).fourthRow D.t Finset.univ x.1 := by
  unfold State.fourthRow
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,h.lifted_four,h.lifted_four]
  simp only [share,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem rows {σ : ℕ → Option I} {N : ℕ} (h₀ : D.Start) (hf : FreshOrder σ N)
    (hr : ∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t)
    (hb : ∀ i, (D.chain σ N).rowRecord D.t D.ref Finset.univ (Finset.range N) i ≤ 1/4) :
    ∀ i, (D.current (kept σ N)).fourthRow D.t Finset.univ i ≤ rowCap D.t := by
  let q := D.chain σ N
  have hs := AgentS45.scalar_records_proof q D.t D.ref Finset.univ h.ht (h.valid_chain hf)
    (fun i _ => h₀.zero i)
  intro i
  have hi := (hs i.val i.property).2
  have he : (q.state 0).live = Finset.univ := ports_all
  rw [he,Finset.univ_inter,Finset.univ_inter] at hi
  have hc : 0 ≤ rowCap D.t := Real.rpow_nonneg h.ht.le _
  have hx : D.lifted.fourthRow D.t Finset.univ i.val ≤ 3/4 * rowCap D.t := by
    rw [h.lifted_row]
    exact mul_le_mul (h.share_bounds i.val.2).2 (hr i.val.1)
      (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  rw [D.rows_on_live]
  exact hi.trans ((add_le_add hx
    (mul_le_mul_of_nonneg_left (hb i.val) hc)).trans (by linarith))

end Physical
end Anderson.Sweep.SplitSweep
