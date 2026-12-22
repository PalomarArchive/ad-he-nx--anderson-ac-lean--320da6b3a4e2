module

public import General.ConcreteContinuationFrame
public import General.ConcreteContinuationChain
public import General.RecordCap
public import General.SharpLoad

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! No assumption about positivity of intermediate pivots or invertibility
of intermediate lag systems is needed. The cumulative J and lag records
suffice for the diagonal estimate. Only live coordinates need lag control. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep

open Matrix AndersonAC AndersonAC.S45 AndersonAC.S45.Initial
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

def Start : Prop :=
  (∀ i, (D.base Finset.univ).g i i = D.r i) ∧ ‖(D.base Finset.univ).K D.t‖ ≤ 1/3

def Budget (σ : ℕ → Option I) (k : ℕ) : Prop :=
  let q := D.chain σ k
  ‖q.Jrecord D.t D.ref (Finset.range k)‖ ≤ power D.t (S45.delta / 10) ∧
  ∀ i ∈ (q.state k).live, ‖q.lagRecord D.t D.ref (Finset.range k) i‖ ≤ power D.t beta

def current (R : Finset I) := (D.live R).state D.ref

def Stable (C : ℝ) (R : Finset I) : Prop :=
  Safe D.t (2*C) (D.current R) ∧ ‖(D.current R).K D.t‖ ≤ 1/2

variable {D} {C : ℝ} {σ : ℕ → Option I} {N : ℕ}

theorem Start.zero (h : D.Start) (x : I × Bool) :
    (D.live Finset.univ).ambientLag D.t D.ref x = 0 := by
  have he : (D.current Finset.univ).rawLag = 0 := by
    funext y
    change (D.live Finset.univ).g y.val y.val - D.ref y.val = 0
    rw [D.entry y.property y.property]
    change (D.weight y.val.2:ℂ) * D.weight y.val.2 *
      (D.base Finset.univ).g y.val.1 y.val.1 - D.ref y.val = 0
    rw [h.1]
    simp [ref,sq]
  have hx : x ∈ (D.live Finset.univ).live := by
    change x ∈ ports Finset.univ
    rw [ports_all]
    exact Finset.mem_univ _
  rw [LiveState.ambientLag,dif_pos hx,State.lag]
  unfold current at he
  rw [he, Matrix.mulVec_zero]
  rfl

namespace Physical

variable (h : D.Physical C)
include h

theorem lag (h₀ : D.Start) (hf : FreshOrder σ N) (hb : D.Budget σ N) :
    ∀ x, ‖(D.current (kept σ N)).lag D.t x‖ ≤ power D.t beta := by
  intro x
  let q := D.chain σ N
  have hr := AgentS45.scalar_records_proof q D.t D.ref Finset.univ h.ht (h.valid_chain hf)
    (fun i _ => h₀.zero i)
  have he := (hr x.val x.property).1
  have hx : x.val ∈ (q.state q.length).live := x.property
  rw [LiveState.ambientLag,dif_pos hx] at he
  exact (congrArg norm he.symm).le.trans (hb.2 x.val x.property)

theorem kernel (hf : FreshOrder σ N) (hb : D.Budget σ N)
    (ht : ‖D.lifted.K D.t‖ + power D.t (S45.delta / 10) < 1)
    (hpiv : ∀ j < N, ∀ x,
      let a := D.current (kept σ j)
      1 - a.K D.t x x ≠ 0 ∧ 0 < a.q x - a.p x * a.F D.t x x) :
    ‖(D.current (kept σ N)).K D.t‖ ≤ ‖D.lifted.K D.t‖ + power D.t (S45.delta / 10) := by
  have hc := zero_lt_one.trans_le h.constant
  have hp (x : I × Bool) : 0 < (D.ref x).im :=
    lt_of_lt_of_le (by positivity) (h.broad_ports x).2
  have hu : ((D.chain σ N).state 0).live = Finset.univ := ports_all
  have hacc := AgentS45.cumulative_schur_proof (D.chain σ N) D.t D.ref h.ht hp
    (h.valid_chain hf) hu (fun j hj => ⟨h.symm _, h.ward _, hpiv j hj⟩)
  exact k_bound _ _ _ hb.1 ht hacc.1

theorem safe (ht : D.t < 1) (h₀ : D.Start) (hf : FreshOrder σ N)
    (hb : D.Budget σ N) (hk : ‖(D.current (kept σ N)).K D.t‖ ≤ 1/2) :
    D.Stable C (kept σ N) := by
  refine ⟨⟨⟨h.ht,ht⟩,?_,h.ward _,isUnit_one_sub_of_norm_lt_one
    (hk.trans_lt (by norm_num)), h.lag h₀ hf hb⟩,hk⟩
  intro i
  have hi := h.broad_ports i.val
  exact ⟨hi.1,hi.2,(Complex.im_le_norm _).trans hi.1⟩

end Physical

theorem stable_prefix {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ > 0, ∀ (I : Type) [Fintype I] [DecidableEq I] (D : SplitSweep I),
    D.Physical C → D.t < t₀ → D.Start →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N → (∀ k ≤ N, D.Budget σ k) →
    ∀ k ≤ N, D.Stable C (kept σ k) := by
  obtain ⟨u,hu,hp⟩ := eventually_pivot (show 1 ≤ 2*C by linarith)
  obtain ⟨v,hv,hv'⟩ := Data.power_caps
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro I _ _ D h ht h₀ σ N hf hb k
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  obtain ⟨ht',he,_⟩ := hv' D.t h.ht ht₂
  have hK : ‖D.lifted.K D.t‖ + power D.t (S45.delta / 10) ≤ 1/2 :=
    (add_le_add (h.contraction.trans h₀.2) he).trans (by norm_num)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn
    have hf' : FreshOrder σ k := fun j hj => hf j (hj.trans_le hkn)
    have hk := h.kernel hf' (hb k hkn) (hK.trans_lt (by norm_num))
      (fun j hj => hp _ h.ht ht₁ _ _ (ih j hj (hj.le.trans hkn)).1)
    exact h.safe ht' h₀ hf' (hb k hkn) (hk.trans hK)

end Anderson.Sweep.SplitSweep
