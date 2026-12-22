module

public import General.Deletion

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Quantitative estimates at the end of one-port deletion. These
retain the initial operator norm and the initial inverse form, so
the bounds do not lose a fixed factor when changing the active set. -/
noncomputable section
namespace Anderson.Sweep.Data
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

def SurvivorControl (D : Data I) (C : ℝ) (L : Finset I) : Prop :=
  let s := (D.live L).state D.r
  (∀ i, ‖s.g i i - s.r i‖ ≤ 10 * C^3 * power D.t beta) ∧
  ‖s.K D.t‖ ≤ ‖D.initialState.K D.t‖ + power D.t (S45.delta / 10) ∧
  Comparison (D.initialState.D D.t) L (s.D D.t) (power D.t (S45.delta / 10)) ∧
  (∀ i, s.fourthRow D.t Finset.univ i ≤ rowCap D.t)

theorem survivor_bounds {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ > 0, ∀ (I : Type) [Fintype I] [DecidableEq I] (D : Data I),
    D.t < t₀ → ∀ (Λ V : Form I), D.Initial C Λ V →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k ≤ N, D.Recorded σ k) → (kept σ N).Nonempty →
    D.SurvivorControl C (kept σ N) := by
  obtain ⟨u,hu,hboot⟩ := bootstrap hC
  obtain ⟨v,hv,hform⟩ := form_cap hC
  obtain ⟨w,hw,hpow⟩ := power_caps
  obtain ⟨z,hz,hk⟩ := kernel_cap hC
  have hc : 0 < C := zero_lt_one.trans_le hC
  let a := (1/2:ℝ) / C
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < beta := by norm_num [beta,S45.delta]
  refine ⟨min (min u v) (min (min w z) (a ^ (1 / beta))),
    lt_min (lt_min hu hv) (lt_min (lt_min hw hz) (Real.rpow_pos_of_pos ha _)),?_⟩
  intro I _ _ D ht Λ V h σ N hf hr hn
  simp only [lt_min_iff] at ht
  obtain ⟨ht1,he,_⟩ := hpow D.t D.ht ht.2.1.1
  have hK : ‖D.initialState.K D.t‖ + power D.t (S45.delta / 10) ≤ 1 / 2 :=
    (add_le_add h.contraction he).trans (by norm_num)
  have htr := hboot I D ht.1.1 h.broad h.ready hK σ N hf hr
  have hp : C * power D.t beta ≤ 1/2 := by
    have hh := Real.rpow_lt_rpow D.ht.le ht.2.2 hb
    rw [← Real.rpow_mul ha.le,one_div_mul_cancel (ne_of_gt hb),Real.rpow_one] at hh
    exact (le_div_iff₀' hc).mp hh.le
  have hs := D.safe ht1 h.broad (htr N le_rfl).1
  refine ⟨fun i => (S45.Initial.broad_prestate_bounds _ _ _ hs hC hp i).1,?_,?_,
    (D.record_valid hf h.ready (hr N le_rfl)).2.2.1⟩
  · exact hk I D ht.2.1.2 h.broad σ N hf (fun j hj => (htr j hj.le).1) _
      (hr N le_rfl).1 (hK.trans_lt (by norm_num))
  · exact hform I D ht.1.2 h.broad σ N hf (fun j hj => (htr j hj.le).1) hn
      h.kernel _ ⟨Real.rpow_nonneg D.ht.le _,he.trans_lt (by norm_num)⟩ (hr N le_rfl).2.1

end Anderson.Sweep.Data
