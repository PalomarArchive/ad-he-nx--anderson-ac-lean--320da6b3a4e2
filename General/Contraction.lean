module

public import General.PrefixControl

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Transporting the J budget to the survivor kernel. Source and target
have different subtype presentations of the same surviving set. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pad_injective {R : Type} [Zero R] (A : Finset ι) :
    Function.Injective (pad (α := R) A) := by
  intro M N he
  ext i j
  have hh := congrArg (fun B : Matrix ι ι R => B i.val j.val) he
  simpa only [pad,i.property,j.property,dif_pos,Subtype.coe_eta] using hh

theorem k_transfer {A B : Finset ι} (he : A = B) (K : CMat A) (S : CMat B)
    (h : pad A (1-K) = pad B S) : ‖K‖ = ‖1-S‖ := by
  subst B
  rw [← pad_injective A h,sub_sub_cancel]

theorem k_bound {A : Finset ι} (K : CMat A) (K₀ J : CMat ι) {ε : ℝ} (hJ : ‖J‖ ≤ ε)
    (hsmall : ‖K₀‖ + ε < 1)
    (he : pad A (1-K) = pad Aᶜᶜ (schur (1-K₀-J) Aᶜ)) :
    ‖K‖ ≤ ‖K₀‖ + ε := by
  have hnorm := (norm_add_le K₀ J).trans (add_le_add le_rfl hJ)
  have hc := AgentS45.schur_contraction_proof (K₀+J) Aᶜ (‖K₀‖+ε)
    ⟨(norm_nonneg _).trans hnorm,hsmall⟩ hnorm
  rw [← sub_add_eq_sub_sub] at he
  rw [k_transfer (compl_compl A).symm _ _ he]
  exact hc.2

namespace Data
variable (D : Data ι)

def initialState := (D.live Finset.univ).ambient D.r
def totalJ (σ : ℕ → Option ι) (N : ℕ) :=
  (D.chain σ N).Jrecord D.t D.r (Finset.range N)
def totalL (σ : ℕ → Option ι) (N : ℕ) :=
  (D.chain σ N).Lrecord D.t D.r (Finset.range N)

theorem kernel_cap {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (D : Data I),
    D.t < t₀ → D.Broad C →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k < N, D.Tracked (kept σ k)) →
    ∀ ε : ℝ, ‖D.totalJ σ N‖ ≤ ε → ‖D.initialState.K D.t‖ + ε < 1 →
    ‖((D.live (kept σ N)).state D.r).K D.t‖ ≤ ‖D.initialState.K D.t‖ + ε := by
  obtain ⟨u,hu,h⟩ := controlled_prefix hC
  refine ⟨u,hu,?_⟩
  intro I _ _ D ht hb σ N hf htr ε hj hk
  exact k_bound _ _ _ hj hk (h I D ht hb σ N hf htr).1

end Data
end Anderson.Sweep
