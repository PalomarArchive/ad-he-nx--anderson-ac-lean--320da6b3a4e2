module

public import General.Bootstrap
public import General.SharpLoad

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial deletion prefix theorem. The ambient recorded budgets imply
the full analytic prestate on every nonempty surviving half-size set,
using only the Fourier data from before the first deletion. -/
noncomputable section
namespace Anderson.Sweep.Data
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

theorem deletion_prestate {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ > 0, ∀ (I : Type) [Fintype I] [DecidableEq I] (D : Data I),
    D.t < t₀ → ∀ (Λ V : Form I), D.Initial C Λ V →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k ≤ N, D.Recorded σ k) →
    (kept σ N).Nonempty → Fintype.card I ≤ 2 * (kept σ N).card →
    Prestate D.t (4 * C) (pull (kept σ N) Λ) (pull (kept σ N) V)
      ((D.live (kept σ N)).state D.r) := by
  obtain ⟨u,hu,hboot⟩ := bootstrap hC
  obtain ⟨v,hv,hform⟩ := form_cap hC
  obtain ⟨w,hw,hpow⟩ := power_caps
  refine ⟨min u (min v w),lt_min hu (lt_min hv hw),?_⟩
  intro I _ _ D ht Λ V h σ N hf hr hn hs
  rw [lt_min_iff,lt_min_iff] at ht
  obtain ⟨ht1,he,ha⟩ := hpow D.t D.ht ht.2.2
  have hK : ‖D.initialState.K D.t‖ + power D.t (S45.delta / 10) ≤ 1 / 2 :=
    (add_le_add h.contraction he).trans (by norm_num)
  have hb := hboot I D ht.1 h.broad h.ready hK σ N hf hr
  have hi := hb N le_rfl
  have hm := hform I D ht.2.1 h.broad σ N hf (fun j hj => (hb j hj.le).1) hn
    h.kernel _ ⟨Real.rpow_nonneg D.ht.le _,he.trans_lt (by norm_num)⟩ (hr N le_rfl).2.1
  have hv := D.record_valid hf h.ready (hr N le_rfl)
  have hc : C ≤ 4 * C := by linarith
  have hc0 : 0 < C := zero_lt_one.trans_le hC
  have hscale := D.ht
  refine ⟨⟨D.ht,ht1⟩,?_,D.symm _,D.ward _,hi.2,hi.1.1,hm.1,hv.2.2.1,
    hv.2.2.2,D.sharp_load hC h ht1 ha _ _ hm,?_,?_,?_⟩
  · intro i
    have hp := h.broad i.val
    exact ⟨hp.1.trans hc,(one_div_le_one_div_of_le hc0 hc).trans hp.2,
      (Complex.im_le_norm _).trans (hp.1.trans hc)⟩
  · intro y hy
    have hx := h.fourier _ (load_neutral hy)
    rw [load_one,load_two] at hx
    refine hx.trans ?_
    have h₁ : 0 ≤ l1 y := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h₂ : 0 ≤ l2sq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg h₁ _)) (Real.rpow_nonneg h₂ _)
  · intro y hy
    have hx := h.dual _ (load_neutral hy)
    rw [load_one,load_two] at hx
    refine hx.trans (add_le_add le_rfl ?_)
    have h₁ : 0 ≤ l1 y := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h₂ : 0 ≤ l2sq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc D.ht.le) (Real.rpow_nonneg h₁ _))
      (Real.rpow_nonneg h₂ _)
  · have hh := volume_survives _ hn hs
    refine (hh.trans (mul_le_mul_of_nonneg_left h.volume (by norm_num))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg D.ht.le _)

end Anderson.Sweep.Data
