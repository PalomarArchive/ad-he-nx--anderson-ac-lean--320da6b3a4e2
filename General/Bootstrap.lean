module

public import General.RecordCap
public import General.DualTransport

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! No assumption of the invertibility of a transformed lag system at
intermediate times. Induction uses the initial contraction margin. -/
noncomputable section
namespace Anderson.Sweep

open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fresh_le {σ : ℕ → Option ι} {N M : ℕ} (hf : FreshOrder σ N) (hm : M ≤ N) :
    FreshOrder σ M := fun j hj => hf j (hj.trans_le hm)

namespace Data

theorem bootstrap {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (D : Data I),
    D.t < t₀ → D.Broad C → D.Ready →
    ‖D.initialState.K D.t‖ + power D.t (S45.delta / 10) ≤ 1 / 2 →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k ≤ N, D.Recorded σ k) →
    ∀ k ≤ N, D.Tracked (kept σ k) ∧
       ‖((D.live (kept σ k)).state D.r).K D.t‖ ≤ 1 / 2 := by
  obtain ⟨u,hu,h⟩ := kernel_cap hC
  refine ⟨u,hu,?_⟩
  intro I _ _ D ht hb h₀ hk σ N hf hr k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn
    have hc := (h I D ht hb σ k (fresh_le hf hkn)
      (fun j hj => (ih j hj (hj.le.trans hkn)).1) _ (hr k hkn).1
      (hk.trans_lt (by norm_num))).trans hk
    have hl := (D.record_valid (fresh_le hf hkn) h₀ (hr k hkn)).2.2.2
    exact ⟨⟨isUnit_one_sub_of_norm_lt_one (hc.trans_lt (by norm_num)),hl⟩,hc⟩

end Data
end Anderson.Sweep
