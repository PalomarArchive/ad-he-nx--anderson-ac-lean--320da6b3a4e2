module

public import General.IncrementMeas
public import General.MonitorStack
public import General.MonitorMoments
public import AndersonAC.S45.TrialInputsProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Portions adapted from Yao Xu, anderson-ac-lean4, Apache 2.0.
   The numerical monitor estimates apply to variable moments and no binary sampler. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]
/-- Lag monitors at a live inner port `w`. -/
theorem lag_kind_a2 {t σ U C4 Cfam : ℝ} {sk : S45.State L} {S cols : Finset L} {B : Matrix L H ℝ}
    (hFT : Universal t σ U C4 Cfam sk S cols B) (ht : 0 < t) (ht1 : t ≤ 1) (hv0 : 0 ≤ σ) (hU : 1 ≤ U) (h2 : U * Real.sqrt σ ≤ C4 * Real.sqrt t)
    (hCfam : 0 < Cfam) (D : ℕ) (e : Fin 2 → Fin D) (he : Function.Injective e) (w : L) :
    (∀ ρ' : L → Measure ℝ, (∀ v, IsProbabilityMeasure (ρ' v)) →
      (∀ v ∈ S, S45.MomentLaw (ρ' v) σ U id) →
      ‖∑ v ∈ S, ∫ z, ΦS_a2 D e (S45.lagInc t sk v z w) ∂(ρ' v)‖ ≤
        Cfam * (S45.logFactor t * (S45.power t (2 * S45.beta) + Real.sqrt t) +
          S45.logFactor t ^ 2 * S45.power t (S45.delta / 2))) ∧
    (∀ z : L → ℝ, (∀ v ∈ S, |z v| ≤ U * Real.sqrt σ) →
      ∑ v ∈ S, (ΦS_a2 D e (S45.lagInc t sk v (z v) w)) ^ 2 ≤
        (Cfam * S45.logFactor t ^ 2 * S45.power t S45.delta) • (1 : S45.CMat (Fin D))) ∧
    (∀ v ∈ S, ∀ z, |z| ≤ U * Real.sqrt σ →
      ‖ΦS_a2 D e (S45.lagInc t sk v z w)‖ ≤
        Cfam * S45.logFactor t * S45.power t (S45.delta / 2)) := by
  have hL := AgentS45.logFactor_pos ht ht1
  have hp : ∀ e, 0 < S45.power t e := fun e => Real.rpow_pos_of_pos ht e
  refine ⟨fun ρ' hρ hmom => ?_, fun z hz => ?_, fun v hv z hz => ?_⟩
  · haveI : ∀ v, IsProbabilityMeasure (ρ' v) := hρ
    have FT := hFT.marginals ρ' hmom
    rw [mean_transfer_a2 ρ' S (fun v z => S45.lagInc t sk v z w)
      (fun v => (measurable_lagInc_a2 t sk v w).aestronglyMeasurable)
      (Cfam * S45.logFactor t * S45.power t (S45.delta / 2))
      (fun v hv => by
        filter_upwards [(hmom v hv).bounded] with z hz
        exact FT.lag_jump v hv z (hz.trans h2) w) (ΦS_a2 D e)]
    exact (ΦS_norm_le D e he _).trans (FT.lag_mean w)
  · have FT := hFT.test hv0 hU
    have hsq := FT.lag_square z (fun v hv => (hz v hv).trans h2) w
    change ∑ v ∈ S, (padInto D e (scalarDilation (S45.lagInc t sk v (z v) w))) ^ 2 ≤ _
    exact stack_scalar_a2 S D e he (fun v => scalarDilation (S45.lagInc t sk v (z v) w))
      (fun v => ‖S45.lagInc t sk v (z v) w‖ ^ 2) (fun v _ => le_of_eq (scalarDilation_sq _)) _
      (by have := hp S45.delta; positivity) hsq
  · have FT := hFT.test hv0 hU
    exact (ΦS_norm_le D e he _).trans (FT.lag_jump v hv z (hz.trans h2) w)

/-- Row monitors at a live inner port `w` with column set `cols`. -/
theorem row_kind_a2 {t σ U C4 Cfam : ℝ} {sk : S45.State L} {S cols : Finset L} {B : Matrix L H ℝ}
    (hFT : Universal t σ U C4 Cfam sk S cols B) (ht : 0 < t) (hv0 : 0 ≤ σ) (hU : 1 ≤ U) (h2 : U * Real.sqrt σ ≤ C4 * Real.sqrt t)
    (hCfam : 0 < Cfam) (D : ℕ) (e : Fin 2 → Fin D) (he : Function.Injective e) (w : L) :
    (∀ ρ' : L → Measure ℝ, (∀ v, IsProbabilityMeasure (ρ' v)) →
      (∀ v ∈ S, S45.MomentLaw (ρ' v) σ U id) →
      ‖∑ v ∈ S, ∫ z, ΦR_a2 D e (S45.fourthProxy t sk cols w v z / S45.rowCap t) ∂(ρ' v)‖ ≤
        Cfam * S45.power t S45.kappa) ∧
    (∀ z : L → ℝ, (∀ v ∈ S, |z v| ≤ U * Real.sqrt σ) →
      ∑ v ∈ S, (ΦR_a2 D e (S45.fourthProxy t sk cols w v (z v) / S45.rowCap t)) ^ 2 ≤
        (Cfam * S45.power t S45.kappa) • (1 : S45.CMat (Fin D))) ∧
    (∀ v ∈ S, ∀ z, |z| ≤ U * Real.sqrt σ →
      ‖ΦR_a2 D e (S45.fourthProxy t sk cols w v z / S45.rowCap t)‖ ≤
        Cfam * S45.power t (S45.kappa / 2)) := by
  have hp : ∀ e, 0 < S45.power t e := fun e => Real.rpow_pos_of_pos ht e
  refine ⟨fun ρ' hρ hmom => ?_, fun z hz => ?_, fun v hv z hz => ?_⟩
  · haveI : ∀ v, IsProbabilityMeasure (ρ' v) := hρ
    have FT := hFT.marginals ρ' hmom
    rw [mean_transfer_a2 ρ' S (fun v z => S45.fourthProxy t sk cols w v z / S45.rowCap t)
      (fun v => ((measurable_fourthProxy_a2 t sk cols w v).div_const _).aestronglyMeasurable)
      (Cfam * S45.power t (S45.kappa / 2))
      (fun v hv => by
        filter_upwards [(hmom v hv).bounded] with z hz
        rw [Real.norm_eq_abs]
        exact FT.row_jump v hv z (hz.trans h2) w) (ΦR_a2 D e)]
    refine (ΦR_norm_le D e he _).trans ?_
    rw [Real.norm_eq_abs]
    exact FT.row_mean w
  · have FT := hFT.test hv0 hU
    have hsq := FT.row_square z (fun v hv => (hz v hv).trans h2) w
    change ∑ v ∈ S, (padInto D e (scalarBlock
      (S45.fourthProxy t sk cols w v (z v) / S45.rowCap t))) ^ 2 ≤ _
    exact stack_scalar_a2 S D e he
      (fun v => scalarBlock (S45.fourthProxy t sk cols w v (z v) / S45.rowCap t))
      (fun v => |S45.fourthProxy t sk cols w v (z v) / S45.rowCap t| ^ 2)
      (fun v _ => scalarBlock_sq_le _) _ (by have := hp S45.kappa; positivity) hsq
  · have FT := hFT.test hv0 hU
    refine (ΦR_norm_le D e he _).trans ?_
    rw [Real.norm_eq_abs]
    exact FT.row_jump v hv z (hz.trans h2) w


end AndersonAC.Monitor
