module

public import General.Safe
public import General.SweepChain

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Quantitative non-degeneracy of the scalar pivots before a candidate
deletion. Bounds are uniform in the number of active sites. -/
noncomputable section
namespace AndersonAC.S45.Initial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pivot {t C : ℝ} (s : State ι) (h : Safe t C s) (hC : 1 ≤ C)
    (hsmall : C * power t beta ≤ 1/2) (hs : 10*C^4*power t beta ≤ 1/2)
    (ht : 400*C^8*t ≤ 1) (i : ι) :
    1 - s.K t i i ≠ 0 ∧ 0 < s.q i - s.p i * s.F t i i := by
  obtain ⟨_,hqp,_,hd,_⟩ := broad_prestate_bounds t C s h hC hsmall i
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hp := (h.broad i).2
  have hq : 1/2 ≤ C * s.q i := by
    have hh := (abs_le.mp hqp).1
    have h₁ := mul_le_mul_of_nonneg_left hh hc.le
    have h₂ := (div_le_iff₀' hc).mp hp.1
    nlinarith
  have hf : 0 ≤ s.F t i i := sq_nonneg _
  have he : s.F t i i ≤ 100*C^6*t := by
    change ‖s.h t i i‖^2 ≤ _
    refine (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt h.scale.1.le]
    ring
  have hu : C^2 * s.F t i i ≤ 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg C)]
  constructor
  · intro hn
    have hk : s.K t i i = 1 := (sub_eq_zero.mp hn).symm
    have hK : ‖s.K t i i‖ = s.F t i i := by
      simp [State.K,State.F,entryAbsSquare,AndersonAC.Blueprint.entrywiseSquare,norm_pow]
    rw [hk,norm_one] at hK
    rw [← hK,mul_one] at hu
    nlinarith
  · have hh : C * (s.p i * s.F t i i) ≤ 1/4 := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (show C * s.p i ≤ C^2 by rw [sq]; exact mul_le_mul_of_nonneg_left hp.2 hc.le) hf).trans hu
    rw [sub_pos]
    exact (mul_lt_mul_iff_right₀ hc).mp (by linarith)

theorem eventually_pivot {C : ℝ} (hc : 1 ≤ C) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ →
    ∀ (I : Type) [Fintype I] [DecidableEq I] (s : State I), Safe t C s →
      ∀ i, 1 - s.K t i i ≠ 0 ∧ 0 < s.q i - s.p i * s.F t i i := by
  obtain ⟨u,hu,_,hb⟩ := exists_small_scale hc
  have hc' : 0 < C := zero_lt_one.trans_le hc
  refine ⟨min u (1/(400*C^8)),lt_min hu (by positivity),?_⟩
  intro t ht hs I _ _ s hh
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  obtain ⟨h₃,h₄⟩ := hb t ht h₁
  exact pivot s hh hc h₃ h₄ ((lt_div_iff₀' (by positivity)).mp h₂).le

end AndersonAC.S45.Initial
