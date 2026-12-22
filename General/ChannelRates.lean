module

public import General.Channel

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The common normalization used by the ordered raw martingale construction. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory S45 Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {P H : Type} [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H]
variable {D : ℕ} {L : Finset P} {kind : MonitorKind}
variable {t v U C r : ℝ} {s : State L} {S cols : Finset L} {B : Matrix L H ℝ}

theorem Rates.silent {ι : Type} (S : Finset ι) (ht : 0 < t) (ht' : t ≤ 1) (hC : 0 < C) :
    Rates (D := D) S t v U C kind (fun _ _ => 0) := by
  have hl := AgentS45.logFactor_pos ht ht'
  obtain ⟨hj,hv,hb⟩ := AgentS45.monitor_nonneg ht ht' kind
  constructor
  · intro ρ _ _
    simp only [integral_zero,Finset.sum_const_zero,norm_zero]
    positivity
  · intro z _
    simp only [zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
    exact smul_nonneg (by positivity) zero_le_one_cmat_a2
  · intro x _ z _
    rw [norm_zero]
    positivity

theorem Channel.rates (q : Channel L H D kind) (hFT : Universal t v U r C s S cols B)
    (ht : 0 < t) (ht' : t ≤ 1) (hv : 0 ≤ v) (hU : 1 ≤ U)
    (hr : U * Real.sqrt v ≤ r * Real.sqrt t) (hC : 0 < C) (hs : s.g.IsSymm) :
    Rates S t v U C kind (q.read t s cols B) := by
  have hl := AgentS45.logFactor_pos ht ht'
  have hc (x : ℝ) : C * (logFactor t * x) / logFactor t = C * x := by
    field_simp
  cases q with
  | kernel I e =>
    obtain ⟨hm,hv',hj⟩ := J_kind_a2 I e e.injective L hFT ht hv hU hr hC
    refine ⟨?_,?_,hj⟩
    · rw [monitorBias,hc]
      exact hm
    · rw [monitorVariance,hc]
      exact hv'
  | laplace e =>
    obtain ⟨hm,hv',hj⟩ := L_kind_a2 e e.injective hFT ht hv hU hr hC hs
    refine ⟨?_,?_,hj⟩
    · rw [monitorBias,hc]
      exact hm
    · rw [monitorVariance,hc]
      exact hv'
  | row w e =>
    obtain ⟨hm,hv',hj⟩ := row_kind_a2 hFT ht hv hU hr hC D e e.injective w
    refine ⟨?_,?_,hj⟩
    · rw [monitorBias,hc]
      exact hm
    · rw [monitorVariance,hc]
      exact hv'
  | lag w e =>
    obtain ⟨hm,hv',hj⟩ := lag_kind_a2 hFT ht ht' hv hU hr hC D e e.injective w
    have hm' : C * monitorBias t .lag / logFactor t =
        C * (logFactor t * (power t (2 * beta) + Real.sqrt t) +
          logFactor t^2 * power t (delta / 2)) := by
      rw [monitorBias]
      field_simp
      <;> ring
    have hv'' : C * monitorVariance t .lag / logFactor t =
        C * logFactor t^2 * power t delta := by
      rw [monitorVariance]
      field_simp
      <;> ring
    have hj' : C * monitorJump t .lag = C * logFactor t * power t (delta / 2) := by
      rw [monitorJump,mul_assoc]
    refine ⟨?_,?_,?_⟩
    · rw [hm']
      exact hm
    · rw [hv'']
      exact hv'
    · rw [hj']
      exact hj
  | silent kind => exact Rates.silent _ ht ht' hC

end AndersonAC.Monitor
