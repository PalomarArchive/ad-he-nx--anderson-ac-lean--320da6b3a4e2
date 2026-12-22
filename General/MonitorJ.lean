module

public import General.MonitorScalars
public import General.MonitorCompress

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Portions adapted from Yao Xu, anderson-ac-lean4, Apache 2.0.
   The numerical monitor estimates apply to variable moments and no binary sampler. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]
variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
def ΦJ_a2 (I : Finset ι₀) {D : ℕ} (e : I ⊕ I → Fin D)
    (L : Finset ι₀) : S45.CMat L →L[ℝ] S45.CMat (Fin D) :=
  clmOf_a2 (fun A => padInto _ e (S45.dilation (compressJ I L A)))
    (fun a b => by rw [compressJ_add, dilation_add, padInto_add])
    (fun c a => by rw [compressJ_smul_a2, dilation_smul_a2, padInto_smul_a2])

theorem ΦJ_norm_le (I : Finset ι₀) {D : ℕ} (e : I ⊕ I → Fin D) (he : Function.Injective e)
    (L : Finset ι₀) (A : S45.CMat L) : ‖ΦJ_a2 I e L A‖ ≤ ‖A‖ := by
  change ‖padInto _ e (S45.dilation (compressJ I L A))‖ ≤ ‖A‖
  rw [padInto_norm _ _ he, dilation_norm]
  exact compressJ_norm_le I L A

theorem J_kind_a2 (I : Finset ι₀) {D : ℕ} (e : I ⊕ I → Fin D) (he : Function.Injective e) (L' : Finset ι₀) {t σ U C4 Cfam : ℝ} {sk : S45.State L'}
    {S cols : Finset L'} {B : Matrix L' H ℝ}
    (hFT : Universal t σ U C4 Cfam sk S cols B) (ht : 0 < t) (hv0 : 0 ≤ σ) (hU : 1 ≤ U) (h2 : U * Real.sqrt σ ≤ C4 * Real.sqrt t) (hCfam : 0 < Cfam) :
    (∀ ρ' : L' → Measure ℝ, (∀ v, IsProbabilityMeasure (ρ' v)) →
      (∀ v ∈ S, S45.MomentLaw (ρ' v) σ U id) →
      ‖∑ v ∈ S, ∫ z, ΦJ_a2 I e L' (S45.Jinc t sk v z) ∂(ρ' v)‖ ≤
        Cfam * S45.power t S45.beta) ∧
    (∀ z : L' → ℝ, (∀ v ∈ S, |z v| ≤ U * Real.sqrt σ) →
      ∑ v ∈ S, (ΦJ_a2 I e L' (S45.Jinc t sk v (z v))) ^ 2 ≤
        (Cfam * S45.power t (S45.delta / 2)) • (1 : S45.CMat (Fin D))) ∧
    (∀ v ∈ S, ∀ z, |z| ≤ U * Real.sqrt σ →
      ‖ΦJ_a2 I e L' (S45.Jinc t sk v z)‖ ≤ Cfam * S45.power t (S45.delta / 4)) := by
  have hp : ∀ e, 0 < S45.power t e := fun e => Real.rpow_pos_of_pos ht e
  refine ⟨fun ρ' hρ hmom => ?_, fun z hz => ?_, fun v hv z hz => ?_⟩
  · haveI : ∀ v, IsProbabilityMeasure (ρ' v) := hρ
    have FT := hFT.marginals ρ' hmom
    rw [mean_transfer_a2 ρ' S (fun v z => S45.Jinc t sk v z)
      (fun v => (measurable_Jinc_a2 t sk v).aestronglyMeasurable)
      (Cfam * S45.power t (S45.delta / 4))
      (fun v hv => by
        filter_upwards [(hmom v hv).bounded] with z hz
        exact FT.J_jump v hv z (hz.trans h2)) (ΦJ_a2 I e L')]
    exact (ΦJ_norm_le I e he L' _).trans FT.J_mean
  · have FT := hFT.test hv0 hU
    have hsq := FT.J_squares z (fun v hv => (hz v hv).trans h2)
    have hR0 : 0 ≤ Cfam * S45.power t (S45.delta / 2) := by
      have := hp (S45.delta / 2); positivity
    change ∑ v ∈ S, (padInto _ e
      (S45.dilation (compressJ I L' (S45.Jinc t sk v (z v))))) ^ 2 ≤ _
    refine stack_dil_a2 S _ e he
      (fun v => compressJ I L' (S45.Jinc t sk v (z v))) _ hR0 ?_ ?_
    · refine (Finset.sum_le_sum fun v _ => compressJ_mul_conjTranspose_le I L' _).trans ?_
      rw [← compressJ_sum]
      exact compressJ_le_smul_one I L' hR0 hsq.1
    · refine (Finset.sum_le_sum fun v _ => compressJ_conjTranspose_mul_le I L' _).trans ?_
      rw [← compressJ_sum]
      exact compressJ_le_smul_one I L' hR0 hsq.2
  · have FT := hFT.test hv0 hU
    exact (ΦJ_norm_le I e he L' _).trans (FT.J_jump v hv z (hz.trans h2))


end AndersonAC.Monitor
