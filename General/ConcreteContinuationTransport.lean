module

public import General.ConcreteContinuationEnergy
public import General.ConcreteTraceForms

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Transport of the relative Laplacian record at any prefix. All the
reserve ports survive, so no extra assumption on the number of ordinary
ports left in the order is required. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45 AndersonAC.S45.Initial
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]
variable {D : SplitSweep I} {C : ℝ} {σ : ℕ → Option I} {N : ℕ}

theorem size_ports (R : Finset I) : Fintype.card I ≤ Fintype.card (ports R) := by
  let f : I → ports R := fun i => ⟨(i,true),(mem_ports _ _).mpr (Or.inl rfl)⟩
  exact Fintype.card_le_of_injective f (fun _ _ h => congrArg (fun x => x.val.1) h)

theorem port_exists [Nonempty I] (R : Finset I) : (ports R).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨(i,true),(mem_ports _ _).mpr (Or.inl rfl)⟩

theorem Physical.laplacian (h : D.Physical C) (hf : FreshOrder σ N) :
    let M := (D.chain σ N).Lrecord D.t D.ref (Finset.range N)
    M.IsSymm ∧ M *ᵥ (fun _ => 1) = 0 := by
  have hs := AgentS45.stepLLaplacian_proof _ (D.chain σ N) D.t D.ref
    (h.valid_chain hf) (fun k _ => h.symm (kept σ k))
  simp only [Sequence.Lrecord]
  constructor
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k hk => (hs k (Finset.mem_range.mp hk)).1
  · rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun k hk => (hs k (Finset.mem_range.mp hk)).2

theorem Physical.compare [Nonempty I] (h : D.Physical C) (hf : FreshOrder σ N)
    (he : constantKernel (D.lifted.D D.t))
    (hε : power D.t (S45.delta / 10) < 1)
    (hb : D.FormBudget σ N)
    (hpiv : ∀ j < N, ∀ x,
      let a := D.current (kept σ j)
      1 - a.K D.t x x ≠ 0 ∧ 0 < a.q x - a.p x * a.F D.t x x) :
    Comparison (D.lifted.D D.t) (ports (kept σ N))
      ((D.current (kept σ N)).D D.t) (power D.t (S45.delta / 10)) := by
  have hc := zero_lt_one.trans_le h.constant
  have hp (x : I × Bool) : 0 < (D.ref x).im :=
    lt_of_lt_of_le (by positivity) (h.broad_ports x).2
  have hu : ((D.chain σ N).state 0).live = Finset.univ := ports_all
  have hacc := AgentS45.cumulative_schur_proof (D.chain σ N) D.t D.ref h.ht hp
    (h.valid_chain hf) hu (fun j hj => ⟨h.symm _, h.ward _, hpiv j hj⟩)
  have hn : (ports (kept σ N))ᶜ ≠ Finset.univ := by
    obtain ⟨x,hx⟩ := port_exists (kept σ N)
    intro heq
    exact (Finset.mem_compl.mp (heq.symm ▸ Finset.mem_univ x)) hx
  obtain ⟨hs,hz⟩ := h.laplacian hf
  exact comparison_transfer (compl_compl (ports (kept σ N))).symm _ _ hacc.2
    (AgentS45.schur_dual_transport_proof _ _ _ _ ⟨Real.rpow_nonneg h.ht.le _,hε⟩ he hs hz hb hn)

theorem prefix_comparison {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ > 0, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (D : SplitSweep I),
    D.Physical C → D.t < t₀ → D.Start → constantKernel ((D.base Finset.univ).D D.t) →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k ≤ N, D.Budget σ k) → D.FormBudget σ N →
    D.Stable C (kept σ N) ∧
    Comparison (D.lifted.D D.t) (ports (kept σ N))
      ((D.current (kept σ N)).D D.t) (power D.t (S45.delta / 10)) := by
  obtain ⟨u,hu,hp⟩ := eventually_pivot (show 1 ≤ 2*C by linarith)
  obtain ⟨v,hv,hv'⟩ := Data.power_caps
  obtain ⟨w,hw,hs⟩ := stable_prefix hC
  refine ⟨min u (min v w),lt_min hu (lt_min hv hw),?_⟩
  intro I _ _ _ D h ht h₀ he σ N hf hb hL
  rw [lt_min_iff,lt_min_iff] at ht
  have hs' := hs _ D h ht.2.2 h₀ σ N hf hb
  have hε := (hv' _ h.ht ht.2.1).2.1
  exact ⟨hs' N le_rfl,h.compare hf (h.lifted_constant h₀ he) (hε.trans_lt (by norm_num)) hL
    (fun j hj => hp _ h.ht ht.1 _ _ (hs' j hj.le).1)⟩

end Anderson.Sweep.SplitSweep
