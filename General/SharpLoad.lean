module

public import General.PreInputs
public import General.DualTransport

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Sharp neutral-charge estimate after deletion. The scalar absorption is
adapted from Yao Xu, PrefixPrestateProof and SweepEndpointProof (Apache 2.0). -/
noncomputable section
namespace Anderson.Sweep.Data
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sharp_coefficient {X Q Λ a ε C t : ℝ} (hC : 1 ≤ C) (ht : 0 ≤ t) (hQ : 0 ≤ Q) (hΛ : 0 ≤ Λ)
    (hε0 : 0 ≤ ε) (hεa : ε ≤ a) (ha : a ≤ 1 / 2)
    (hX : X ≤ ((1 + a) * Q + C * t * Λ) / (1 - ε)) :
    X ≤ (1 + 4 * C * a) * Q + 4 * C * t * Λ := by
  have h1ε : 0 < 1 - ε := by linarith
  refine hX.trans ((div_le_iff₀ h1ε).2 ?_)
  have ha0 : 0 ≤ a := hε0.trans hεa
  have hA : (1 + a) * Q ≤ (1 + 4 * C * a) * Q * (1 - ε) := by
    have hCε : 1 ≤ 2 * C * (1 - ε) := by nlinarith
    have h2a : 2 * a ≤ 4 * C * a * (1 - ε) := by
      nlinarith [mul_le_mul_of_nonneg_left hCε ha0]
    have : 1 + a ≤ (1 + 4 * C * a) * (1 - ε) := by nlinarith
    nlinarith
  have hB : C * t * Λ ≤ 4 * C * t * Λ * (1 - ε) := by
    have hCtΛ : 0 ≤ C * t * Λ := by positivity
    nlinarith
  nlinarith
private theorem power_cut {e a : ℝ} (he : 0 < e) (ha : 0 < a) :
    ∃ t0 > 0, ∀ t, 0 < t → t < t0 → power t e < a := by
  refine ⟨a ^ (1 / e), Real.rpow_pos_of_pos ha _, fun t ht htt => ?_⟩
  have h := Real.rpow_lt_rpow ht.le htt he
  unfold power
  rwa [← Real.rpow_mul ha.le, one_div_mul_cancel (ne_of_gt he), Real.rpow_one] at h

theorem power_caps :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ →
    t < 1 ∧ power t (S45.delta / 10) ≤ 1 / 6 ∧ power t kappa ≤ 1 / 2 := by
  obtain ⟨u,hu,he⟩ := power_cut (show 0 < S45.delta / 10 by norm_num [S45.delta])
    (show (0:ℝ) < 1 / 6 by norm_num)
  obtain ⟨v,hv,ha⟩ := power_cut (show 0 < kappa by norm_num [kappa,S45.delta])
    (show (0:ℝ) < 1 / 2 by norm_num)
  refine ⟨min 1 (min u v),lt_min zero_lt_one (lt_min hu hv),?_⟩
  intro t ht hs
  rw [lt_min_iff,lt_min_iff] at hs
  exact ⟨hs.1,(he t ht hs.2.1).le,(ha t ht hs.2.2).le⟩

variable (D : Data ι) {C : ℝ} {Λ V : Form ι}

theorem sharp_load (hc : 1 ≤ C) (h : D.Initial C Λ V)
    (ht : D.t < 1) (ha : power D.t kappa ≤ 1 / 2)
    (A : Finset ι) (M : RMat A)
    (he : Comparison (D.initialState.D D.t) A M (power D.t (S45.delta / 10))) :
    ∀ y, neutral y → dualForm (qform M) y ≤
    (1 + 4 * C * power D.t kappa) * (∑ i, y i ^ 2 / (D.r i.val).im ^ 2) +
      4 * C * D.t * pull A Λ y := by
  intro y hy
  have hn := load_neutral hy
  have hε : 0 ≤ power D.t (S45.delta / 10) := Real.rpow_nonneg D.ht.le _
  have hεa : power D.t (S45.delta / 10) ≤ power D.t kappa :=
    Real.rpow_le_rpow_of_exponent_ge D.ht ht.le (by norm_num [kappa,S45.delta])
  have hs := h.sharp _ hn
  rw [load_weight A y (fun i => (D.r i).im)] at hs
  refine sharp_coefficient hc D.ht.le (Finset.sum_nonneg fun i _ => by positivity)
    (h.positive _ hn) hε hεa ha ((he.2 y hy).2.trans ?_)
  exact div_le_div_of_nonneg_right hs (by linarith)

end Anderson.Sweep.Data
