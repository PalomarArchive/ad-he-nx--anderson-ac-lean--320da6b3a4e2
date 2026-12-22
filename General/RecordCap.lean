module

public import General.Contraction
public import AndersonAC.S45.RecordsProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial deletion with no reserve. The full row proxy and lag record
on the ambient torus control the actual restricted matrices. -/
noncomputable section
namespace Anderson.Sweep.Data
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Data ι)

def Ready : Prop :=
  (∀ i, (D.live Finset.univ).g i i = D.r i) ∧
  ∀ i, D.initialState.fourthRow D.t Finset.univ i ≤ 3 / 4 * rowCap D.t

theorem starting_lag (h : D.Ready) (i : ι) :
    (D.live Finset.univ).ambientLag D.t D.r i = 0 := by
  let a := D.live Finset.univ
  have hz : (a.state D.r).rawLag = 0 := by
    funext j
    exact sub_eq_zero.mpr (h.1 j.val)
  have hi : i ∈ a.live := Finset.mem_univ _
  change a.ambientLag _ _ _ = _
  rw [LiveState.ambientLag, dif_pos hi, State.lag, hz, Matrix.mulVec_zero]
  rfl

def Recorded (σ : ℕ → Option ι) (k : ℕ) : Prop :=
  let q := D.chain σ k
  ‖D.totalJ σ k‖ ≤ power D.t (S45.delta / 10) ∧
  formAbsLe (qform (D.totalL σ k)) (qform (D.initialState.D D.t)) (power D.t (S45.delta / 10)) ∧
  (∀ i, ‖q.lagRecord D.t D.r (Finset.range k) i‖ ≤ power D.t beta) ∧
  ∀ i, q.rowRecord D.t D.r Finset.univ (Finset.range k) i ≤ 1 / 4

theorem rows_on_live (a : LiveState ι) (i : a.live) :
    (a.state D.r).fourthRow D.t Finset.univ i =
    ∑ j ∈ a.live, ‖(a.ambient D.r).h D.t i j‖ ^ 4 := by
  unfold State.fourthRow
  rw [← Finset.sum_coe_sort a.live]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := i.property
  have hj := j.property
  simp only [State.h, LiveState.ambient, Matrix.smul_apply, smul_eq_mul, mask, pad,
    hi, hj, dif_pos, Subtype.coe_eta, LiveState.state]

theorem record_valid {σ : ℕ → Option ι} {N : ℕ} (hf : FreshOrder σ N)
    (h₀ : D.Ready) (hr : D.Recorded σ N) :
    (D.chain σ N).valid D.t D.r (D.initialState.D D.t) N := by
  let q := D.chain σ N
  have h := AgentS45.scalar_records_proof q D.t D.r Finset.univ D.ht (D.valid_chain hf)
    (fun i _ => D.starting_lag h₀ i)
  refine ⟨hr.1, hr.2.1, ?_, ?_⟩
  · intro i
    have hu := (h i.val i.property).2
    have he : (q.state 0).live = Finset.univ := rfl
    rw [he,Finset.univ_inter,Finset.univ_inter] at hu
    have hb : 0 ≤ rowCap D.t := Real.rpow_nonneg D.ht.le _
    rw [D.rows_on_live]
    refine hu.trans ?_
    exact (add_le_add (h₀.2 i.val)
      (mul_le_mul_of_nonneg_left (hr.2.2.2 i.val) hb)).trans (by linarith)
  · intro i
    have hl := (h i.val i.property).1
    have hh : i.val ∈ (q.state q.length).live := i.property
    rw [LiveState.ambientLag, dif_pos hh] at hl
    exact (congrArg norm hl.symm).le.trans (hr.2.2.1 i.val)

end Anderson.Sweep.Data
