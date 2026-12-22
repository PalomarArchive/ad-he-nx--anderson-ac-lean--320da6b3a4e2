module

public import General.ConcreteContinuationEntry
public import AndersonAC.S45.SweepEndpointProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The outgoing kernel and fourth rows live on the reserve frame.
Thus the kernel grows only by the J error and the fourth rows contract
with the square of the remaining damping fraction. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep

open Matrix AndersonAC AndersonAC.S45 AndersonAC.S45.Initial
open scoped Matrix.Norms.L2Operator Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

def outgoing : S45.State I := ⟨D.finish⁻¹,D.r⟩

def reserveEquiv : I ≃ (D.live ∅).live where
  toFun i := ⟨(i,true),D.keep_true i⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    have hh := (mem_ports ∅ x.val).mp x.property
    have h : x.val.2 = true := hh.resolve_right (Finset.notMem_empty _)
    change (x.val.1,true) = x.val
    rw [← h]

theorem sum_reserves (f : I × Bool → ℝ) :
    ∑ y ∈ ports (∅ : Finset I), f y = ∑ i, f (i,true) := by
  rw [ports, Finset.sum_filter,Fintype.sum_prod_type]
  simp [Fintype.sum_bool]

theorem reserve_rows (i : I) :
    D.lifted.fourthRow D.t (ports ∅) (i,true) =
      ∑ j, ‖D.lifted.h D.t (i,true) (j,true)‖^4 := by
  exact sum_reserves (fun y => ‖D.lifted.h D.t (i,true) y‖^4)

def ReserveBudget (σ : ℕ → Option I) (N : ℕ) (B : ℝ) :=
  ∀ i, (D.chain σ N).rowRecord D.t D.ref (ports ∅) (Finset.range N) (i,true) ≤
    B * power D.t (S45.delta / 2000)

variable {D} {C : ℝ} {σ : ℕ → Option I} {N : ℕ}

namespace Physical
variable (h : D.Physical C)
include h

theorem reserve_h (i j : I) :
    ((D.live ∅).ambient D.ref).h D.t (i,true) (j,true) =
      D.outgoing.h (D.θ * D.t) i j := by
  have hp : 0 ≤ D.θ := by linarith [h.range.1]
  have hw : (D.weight true : ℂ) * D.weight true = (Real.sqrt D.θ:ℂ) := by
    rw [← sq,← Complex.ofReal_pow,h.weight_two]
    rfl
  change (Real.sqrt D.t:ℂ) * mask (D.live ∅).live (D.live ∅).g (i,true) (j,true) =
    (Real.sqrt (D.θ * D.t):ℂ) * D.finish⁻¹ i j
  rw [← D.masked,D.entry (D.keep_true i) (D.keep_true j),D.full_empty,Real.sqrt_mul hp,
    Complex.ofReal_mul]
  dsimp only
  rw [hw]
  ring

theorem reserve_K :
    ‖D.outgoing.K (D.θ*D.t)‖ = ‖(D.current ∅).K D.t‖ := by
  rw [← AgentS45.norm_submatrix_equiv D.reserveEquiv ((D.current ∅).K D.t)]
  congr 1
  apply Matrix.ext
  intro i j
  change (D.outgoing.h (D.θ*D.t) i j)^2 =
    ((D.current ∅).h D.t (D.reserveEquiv i) (D.reserveEquiv j))^2
  rw [← h.reserve_h]
  change ((Real.sqrt D.t:ℂ) * mask (D.live ∅).live (D.live ∅).g (i,true) (j,true))^2 = _
  rw [← D.masked]
  rfl

theorem initial_reserves (i : I) :
    D.lifted.fourthRow D.t (ports ∅) (i,true) =
      D.θ^2 * (D.base Finset.univ).fourthRow D.t Finset.univ i := by
  rw [D.reserve_rows,State.fourthRow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.lifted_four,sq]
  rfl

theorem outgoing_rows {B : ℝ} (h₀ : D.Start) (hf : FreshOrder σ N) (he : kept σ N = ∅)
    (hr : ∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t)
    (hb : D.ReserveBudget σ N B) :
    ∀ i, D.outgoing.fourthRow (D.θ * D.t) Finset.univ i ≤
      (D.θ^2 + B * power D.t (S45.delta / 2000)) * rowCap D.t := by
  intro i
  let q := D.chain σ N
  have hs := AgentS45.scalar_records_proof q D.t D.ref (ports ∅) h.ht (h.valid_chain hf)
    (fun x _ => h₀.zero x)
  have heq : q.state q.length = D.live ∅ := by
    change D.live (kept σ N) = _
    rw [he]
  have hi := (hs (i,true) (by rw [heq]; exact D.keep_true i)).2
  have hstart : (q.state 0).live = Finset.univ := ports_all
  have hend : (D.live ∅).live = ports ∅ := rfl
  rw [heq,hend,hstart,Finset.inter_self,Finset.inter_univ,sum_reserves] at hi
  simp only [h.reserve_h] at hi
  have hcap : 0 ≤ rowCap D.t := Real.rpow_nonneg h.ht.le _
  have hl := (h.initial_reserves i).le.trans (mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _))
  exact hi.trans ((add_le_add hl (mul_le_mul_of_nonneg_left (hb i) hcap)).trans_eq (by ring))

end Physical

theorem outgoing_kernel {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ > 0, ∀ (I : Type) [Fintype I] [DecidableEq I] (D : SplitSweep I),
    D.Physical C → D.t < t₀ → D.Start → D.Successful →
    ‖D.outgoing.K (D.θ*D.t)‖ ≤ ‖(D.base Finset.univ).K D.t‖ + power D.t (S45.delta/10) := by
  obtain ⟨u,hu,hpre⟩ := stable_prefix hC
  obtain ⟨v,hv,hp⟩ := eventually_pivot (show 1 ≤ 2*C by linarith)
  obtain ⟨w,hw,hpow⟩ := Data.power_caps
  refine ⟨min u (min v w),lt_min hu (lt_min hv hw),?_⟩
  intro I _ _ D h ht h₀ hs
  obtain ⟨σ,N,hf,he,hb⟩ := hs
  rw [lt_min_iff,lt_min_iff] at ht
  have ha := hpre I D h ht.1 h₀ σ N hf hb
  have hm := (hpow D.t h.ht ht.2.2).2.1
  have hk := (add_le_add (h.contraction.trans h₀.2) hm).trans_lt (by norm_num : (1:ℝ)/3+1/6 < 1)
  have hfinal := h.kernel hf (hb N le_rfl) hk
    (fun j hj => hp _ h.ht ht.2.1 _ _ (ha j hj.le).1)
  rw [he,← h.reserve_K] at hfinal
  exact hfinal.trans (add_le_add h.contraction le_rfl)

end Anderson.Sweep.SplitSweep
