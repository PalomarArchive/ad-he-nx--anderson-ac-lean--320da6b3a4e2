module

public import General.PortRates
public import General.Increment

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A running matrix monitor is specified by the current state, deterministic
form estimates, its active labels and the linear map used to record the
increment. This witness has no mean, variance, jump or probability field. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory S45 Matrix AgentS45.Logarithmic
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

inductive Step {ι : Type} {D : ℕ} (C t : ℝ) (kind : MonitorKind) (R : Finset ι)
    (f : ι → ℝ → CMat (Fin D)) : Prop where
  | ofState (P H : Type) [Fintype P] [DecidableEq P] [Fintype H] [DecidableEq H]
      (S : Finset ι) (hS : S ⊆ R) (L : Finset P) (s : State L) (Λ V A : Form L) (cols : Finset L) (B : Matrix L H ℝ)
      (e : ι → L) (r : L → ι) (q : Channel L H D kind)
      (hzero : ∀ i ∈ R, i ∉ S → ∀ z, f i z = 0)
      (hre : ∀ i ∈ S, r (e i) = i)
      (hread : ∀ i ∈ S, ∀ z, f i z = q.read t s cols B (e i) z)
      (hpre : Prestate t C Λ V s) (hrow : rowNorm (s.P t) ≤ C * logFactor t)
      (hD : ∀ x, qform (s.D t) x ≤ C * A x)
      (hB : ∀ y, A (B *ᵥ y) ≤ C * l2sq y)
      (hdual : ∀ y, neutral y → l2sq (Bᵀ *ᵥ y) ≤ C * V y) :
      Step C t kind R f
  | off (hzero : ∀ i ∈ R, ∀ z, f i z = 0) : Step C t kind R f

theorem step_rates {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) :
    ∃ Z : ℝ, C ≤ Z ∧ ∃ t₀ > 0,
    ∀ {t v : ℝ}, 0 < t → t ≤ 1 → t < t₀ → 0 ≤ v → v ≤ t → t-v ≤ 4*t^2 →
    ∀ {ι : Type} {D : ℕ} {kind : MonitorKind} {R : Finset ι}
      {f : ι → ℝ → CMat (Fin D)}, Step C t kind R f →
      Rates R t v (K*logFactor t^2) (Z*logFactor t^16) kind f := by
  obtain ⟨Z,hZ,u,hu,h⟩ := increments hC hK
  refine ⟨Z,hZ,u,hu,?_⟩
  intro t v ht ht' htu hv hv' hgap ι D kind R f hw
  have hl := (Anderson.LogLoss.at_small ht ht').1
  have hL : 1 ≤ K*logFactor t^2 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hl)
  have hc : 0 < Z*logFactor t^16 :=
    zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le (hC.trans hZ) (one_le_pow₀ hl))
  cases hw with
  | ofState P H S hS L s Λ V A cols B e r q hz hre hread hpre hrow hD hB hdual =>
    have hFT : Universal t v (K*logFactor t^2) (radius t (K*logFactor t^2) v)
        (Z*logFactor t^16) s (S.image e) cols B :=
      fun Ω _ μ _ ξ hm => h L H Ω μ t v s Λ A V (S.image e) cols B ξ
        htu hv' hgap hpre hrow hm hD hB hdual
    have hnonneg : 0 ≤ Z*logFactor t^16 * monitorJump t kind := by
      exact mul_nonneg hc.le (AgentS45.monitor_nonneg ht ht' kind).1
    apply Rates.add_skips hnonneg hS hz
    exact (q.rates hFT ht ht' hv hL (radius_eq ht).symm.le hc hpre.symmetric).relabel
      e r rfl hre f hread
  | off hz =>
    classical
    have hh := Rates.silent (D := D) (v := v) (U := K * logFactor t^2)
      (kind := kind) R ht ht' hc
    exact hh.relabel id id (by simp) (fun _ _ => rfl) f hz

end AndersonAC.Monitor
