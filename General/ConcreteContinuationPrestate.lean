module

public import General.ConcreteContinuationTransport

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The analytic prestate at an arbitrary successful prefix of a split
sweep. Only the initial site energy and the cumulative record bounds at
the prefix are used. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]
variable {D : SplitSweep I} {C H : ℝ} {Λ : Form I} {R : Finset I}

/-- The extra 0.1 in the first sharp coefficient is absorbed by the
same allowance as in later sweeps. -/
private theorem sharp_scalar {X Q Λ a ε C t : ℝ} (hC : 1 ≤ C) (ht : 0 ≤ t) (hQ : 0 ≤ Q)
    (hΛ : 0 ≤ Λ) (hε0 : 0 ≤ ε) (hεa : ε ≤ a) (he : ε ≤ 1/6)
    (hX : X ≤ ((1 + 1.1 * a) * Q + C * t * Λ) / (1 - ε)) :
    X ≤ (1 + 4 * C * a) * Q + 4 * C * t * Λ := by
  refine hX.trans ((div_le_iff₀ (by linarith : 0 < 1 - ε)).mpr ?_)
  have ha := hε0.trans hεa
  have hh : 3 ≤ 4*C*(1-ε) := by nlinarith
  have h₁ : 1 + 1.1 * a ≤ (1 + 4 * C * a) * (1 - ε) := by
    nlinarith [mul_le_mul_of_nonneg_right hh ha]
  have h₂ : 0 ≤ C*t*Λ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h₁ hQ,mul_le_mul_of_nonneg_right he h₂]

theorem Physical.sharp_current (h : D.Physical C) (h₀ : D.Start) (he : D.Fourier C Λ)
    (ht : D.t < 1) (ha : power D.t (S45.delta / 10) ≤ 1/6)
    (hm : Comparison (D.lifted.D D.t) (ports R) ((D.current R).D D.t)
      (power D.t (S45.delta / 10))) (hH : 4*C ≤ H)
    (y : ports R → ℝ) (hy : neutral y) :
    (D.current R).X D.t y ≤
    (1 + H * power D.t kappa) * (∑ i, y i ^ 2 / (D.current R).p i ^ 2) +
      H * D.t * pull (ports R) (D.siteForm Λ) y := by
  have hn := load_neutral hy
  have hε : 0 ≤ power D.t (S45.delta / 10) := Real.rpow_nonneg h.ht.le _
  have hεa : power D.t (S45.delta / 10) ≤ power D.t kappa :=
    Real.rpow_le_rpow_of_exponent_ge h.ht ht.le (by norm_num [kappa,S45.delta])
  have hs := h.lifted_sharp h₀ he _ hn
  rw [load_weight (ports R) y (fun i => (D.ref i).im)] at hs
  have hp : 0 ≤ pull (ports R) (D.siteForm Λ) y :=
    he.positive _ (AgentS45.sumCharge_neutral D.portMap _ hn)
  have hq : 0 ≤ ∑ i, y i ^ 2 / (D.current R).p i ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hk : 0 ≤ power D.t kappa := Real.rpow_nonneg h.ht.le _
  refine le_trans (sharp_scalar h.constant h.ht.le hq hp hε hεa ha
    ((hm.2 y hy).2.trans (div_le_div_of_nonneg_right hs (by linarith)))) ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hH hk)) hq)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH h.ht.le) hp)

theorem port_volume [Nonempty I] (R : Finset I) :
    1 / (Fintype.card (ports R) : ℝ) ≤ 1 / (Fintype.card I : ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast Fintype.card_pos (α := I))
    (by exact_mod_cast size_ports R)

theorem prefix_prestate {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ > 0, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (D : SplitSweep I)
      (Λ : Form I) (H : ℝ), 4*C ≤ H →
    D.Physical C → D.t < t₀ → D.Start → D.Fourier C Λ →
    (∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t) →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k ≤ N, D.FullBudget σ k) → D.FormBudget σ N →
    let L := ports (kept σ N)
    Prestate D.t H (pull L (D.siteForm Λ)) (pull L (D.portDual Λ)) (D.current (kept σ N)) := by
  obtain ⟨u,hu,hcomp⟩ := prefix_comparison hC
  obtain ⟨v,hv,hpow⟩ := Data.power_caps
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro I _ _ _ D Λ H hH h ht h₀ he hr σ N hf hb hL L
  obtain ⟨htu,htv⟩ := lt_min_iff.mp ht
  obtain ⟨⟨hs,hk⟩,hm⟩ := hcomp I D h htu h₀ he.kernel σ N hf (fun i hi => (hb i hi).1) hL
  obtain ⟨ht1,ha,_⟩ := hpow _ h.ht htv
  have hc : 2*C ≤ H := by linarith
  have hpow' (y : L → ℝ) (hy : neutral y) :
      pull L (D.siteForm Λ) y ≤ H * power (l1 y) (4/3) * power (l2sq y) (1/3) := by
    have hu := h.port_fourier he _ (load_neutral hy)
    rw [load_one,load_two] at hu
    have h₁ : 0 ≤ l1 y := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h₂ : 0 ≤ l2sq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg h₁ _)) (Real.rpow_nonneg h₂ _))
  refine ⟨hs.scale,?_,h.symm _,hs.ward,hk,hs.invertible,hm.1,h.rows h₀ hf hr (hb N le_rfl).2,
    hs.lag_cap,h.sharp_current h₀ he ht1 ha hm hH,hpow',?_,?_⟩
  · intro i
    obtain ⟨h₁,h₂,h₃⟩ := hs.broad i
    exact ⟨h₁.trans hc,(one_div_le_one_div_of_le (by linarith) hc).trans h₂,h₃.trans hc⟩
  · intro y hy
    change l2sq (zeroLoad L y) + D.t * pull L (D.siteForm Λ) y ≤ _
    rw [load_two]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hpow' y hy) h.ht.le).trans (by
      apply le_of_eq; ring))
  · exact ((port_volume _).trans he.volume).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h.ht.le _))

end Anderson.Sweep.SplitSweep
