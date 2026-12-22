module

public import General.Contraction
public import AndersonAC.S45.FormDualityProof
public import AndersonAC.S45.StepLProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Transfer the relative Laplacian error to the actual surviving indices.
The comparison is on all neutral loads, with the original load extended by zero. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Comparison (D : RMat ι) (A : Finset ι) (M : RMat A) (ε : ℝ) : Prop :=
  constantKernel M ∧ ∀ y : A → ℝ, neutral y →
    dualForm (qform D) (fun i => if hi : i ∈ A then y ⟨i,hi⟩ else 0) / (1 + ε) ≤
      dualForm (qform M) y ∧
    dualForm (qform M) y ≤
      dualForm (qform D) (fun i => if hi : i ∈ A then y ⟨i,hi⟩ else 0) / (1 - ε)

theorem comparison_transfer {D : RMat ι} {A B : Finset ι} (he : A = B)
    (M : RMat A) (N : RMat B) (h : pad A M = pad B N) {ε : ℝ}
    (hn : Comparison D B N ε) : Comparison D A M ε := by
  subst B
  rwa [pad_injective A h]

namespace Data
variable (D : Data ι)

theorem laplacian {σ : ℕ → Option ι} {N : ℕ} (hf : FreshOrder σ N) :
    (D.totalL σ N).IsSymm ∧ D.totalL σ N *ᵥ (fun _ => 1) = 0 := by
  have hs := AgentS45.stepLLaplacian_proof ι (D.chain σ N) D.t D.r
    (D.valid_chain hf) (fun k _ => D.symm (kept σ k))
  unfold totalL Sequence.Lrecord
  constructor
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k hk => (hs k (Finset.mem_range.mp hk)).1
  · rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun k hk => (hs k (Finset.mem_range.mp hk)).2

theorem form_cap {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (D : Data I),
    D.t < t₀ → D.Broad C →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k < N, D.Tracked (kept σ k)) → (kept σ N).Nonempty →
    constantKernel (D.initialState.D D.t) →
    ∀ ε : ℝ, 0 ≤ ε ∧ ε < 1 →
    formAbsLe (qform (D.totalL σ N)) (qform (D.initialState.D D.t)) ε →
    Comparison (D.initialState.D D.t) (kept σ N)
      (((D.live (kept σ N)).state D.r).D D.t) ε := by
  obtain ⟨u,hu,h⟩ := controlled_prefix hC
  refine ⟨u,hu,?_⟩
  intro I _ _ D ht hb σ N hf htr hn hD ε hε hL
  have hp : (kept σ N)ᶜ ≠ Finset.univ := by
    obtain ⟨x,hx⟩ := hn
    intro he
    exact (Finset.mem_compl.mp (he.symm ▸ Finset.mem_univ x)) hx
  obtain ⟨hs,hz⟩ := D.laplacian hf
  exact comparison_transfer (compl_compl (kept σ N)).symm _ _
    (h I D ht hb σ N hf htr).2
    (AgentS45.schur_dual_transport_proof _ _ _ ε hε hD hs hz hL hp)

end Data
end Anderson.Sweep
