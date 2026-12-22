module

public import General.MonitorScalars
public import General.MonitorComplex
public import AndersonAC.S45.LaplacianProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Portions adapted from Yao Xu, anderson-ac-lean4, Apache 2.0.
   The numerical monitor estimates apply to variable moments and no binary sampler. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]
def ΦL_a2 {D : ℕ} (e : H ⊕ H → Fin D) :
    S45.RMat H →L[ℝ] S45.CMat (Fin D) :=
  clmOf_a2 (fun X => padInto _ e (S45.dilation (X.map (fun a : ℝ => (a : ℂ)))))
    (fun a b => by rw [map_ofReal_add_a2, dilation_add, padInto_add])
    (fun c a => by rw [map_ofReal_smul_a2, dilation_smul_a2, padInto_smul_a2])

theorem ΦL_norm_le {D : ℕ} (e : H ⊕ H → Fin D) (he : Function.Injective e)
    (X : S45.RMat H) : ‖ΦL_a2 e X‖ ≤ ‖X‖ := by
  change ‖padInto _ e (S45.dilation (X.map (fun a : ℝ => (a : ℂ))))‖ ≤ ‖X‖
  rw [padInto_norm _ _ he, dilation_norm]
  exact real_map_complex_norm_le X

theorem pullback_isSymm_a2 {ι H : Type*} (B : Matrix ι H ℝ) {X : S45.RMat ι} (hX : X.IsSymm)
    [Fintype ι] [Fintype H] : (S45.pullback B X).IsSymm := by
  unfold S45.pullback
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hX.eq, Matrix.mul_assoc]

theorem map_ofReal_conjTranspose_a2 {H : Type*} {X : S45.RMat H} (hX : X.IsSymm) :
    (X.map (fun a : ℝ => (a : ℂ)))ᴴ = X.map (fun a : ℝ => (a : ℂ)) := by
  ext a b
  simp [Matrix.conjTranspose_apply, hX.apply a b]

/-- The `L` monitor. -/
theorem L_kind_a2 {D : ℕ} (e : H ⊕ H → Fin D) (he : Function.Injective e) {t σ U C4 Cfam : ℝ} {sk : S45.State L}
    {S cols : Finset L} {B : Matrix L H ℝ}
    (hFT : Universal t σ U C4 Cfam sk S cols B) (ht : 0 < t) (hv0 : 0 ≤ σ) (hU : 1 ≤ U) (h2 : U * Real.sqrt σ ≤ C4 * Real.sqrt t) (hCfam : 0 < Cfam)
    (hsym : sk.g.IsSymm) :
    (∀ ρ' : L → Measure ℝ, (∀ v, IsProbabilityMeasure (ρ' v)) →
      (∀ v ∈ S, S45.MomentLaw (ρ' v) σ U id) →
      ‖∑ v ∈ S, ∫ z, ΦL_a2 e (S45.pullback B (S45.Linc t sk v z)) ∂(ρ' v)‖ ≤
        Cfam * S45.power t S45.beta) ∧
    (∀ z : L → ℝ, (∀ v ∈ S, |z v| ≤ U * Real.sqrt σ) →
      ∑ v ∈ S, (ΦL_a2 e (S45.pullback B (S45.Linc t sk v (z v)))) ^ 2 ≤
        (Cfam * S45.power t (S45.delta / 2)) • (1 : S45.CMat (Fin D))) ∧
    (∀ v ∈ S, ∀ z, |z| ≤ U * Real.sqrt σ →
      ‖ΦL_a2 e (S45.pullback B (S45.Linc t sk v z))‖ ≤ Cfam * S45.power t (S45.delta / 4)) := by
  have hp : ∀ e, 0 < S45.power t e := fun e => Real.rpow_pos_of_pos ht e
  refine ⟨fun ρ' hρ hmom => ?_, fun z hz => ?_, fun v hv z hz => ?_⟩
  · haveI : ∀ v, IsProbabilityMeasure (ρ' v) := hρ
    have FT := hFT.marginals ρ' hmom
    rw [mean_transfer_a2 ρ' S (fun v z => S45.pullback B (S45.Linc t sk v z))
      (fun v => (measurable_pullback_Linc_a2 t sk v B).aestronglyMeasurable)
      (Cfam * S45.power t (S45.delta / 4))
      (fun v hv => by
        filter_upwards [(hmom v hv).bounded] with z hz
        exact FT.L_jump v hv z (hz.trans h2)) (ΦL_a2 e)]
    exact (ΦL_norm_le e he _).trans FT.L_mean
  · have FT := hFT.test hv0 hU
    have hsq := FT.L_square z (fun v hv => (hz v hv).trans h2)
    have hR0 : 0 ≤ Cfam * S45.power t (S45.delta / 2) := by
      have := hp (S45.delta / 2); positivity
    have hsymX : ∀ v, (S45.pullback B (S45.Linc t sk v (z v))).IsSymm := fun v =>
      pullback_isSymm_a2 B (AgentS45.Linc_symmetric t sk v (z v) hsym)
    have hC := real_sq_sum_le_complex S (fun v => S45.pullback B (S45.Linc t sk v (z v))) _ hsq
    change ∑ v ∈ S, (padInto _ e
      (S45.dilation ((S45.pullback B (S45.Linc t sk v (z v))).map (fun a : ℝ => (a : ℂ))))) ^ 2 ≤ _
    refine stack_dil_a2 S _ e he
      (fun v => (S45.pullback B (S45.Linc t sk v (z v))).map (fun a : ℝ => (a : ℂ))) _ hR0 ?_ ?_
    · refine le_of_eq_of_le ?_ hC
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_ofReal_conjTranspose_a2 (hsymX v), sq]
    · refine le_of_eq_of_le ?_ hC
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_ofReal_conjTranspose_a2 (hsymX v), sq]
  · have FT := hFT.test hv0 hU
    exact (ΦL_norm_le e he _).trans (FT.L_jump v hv z (hz.trans h2))


end AndersonAC.Monitor
