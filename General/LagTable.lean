module

public import General.JTable
public import AndersonAC.S45.LagProof

-- Adapted for Lean 4.35.0 with explicit module visibility.
@[expose] public section
/-! Adapted from Yao Xu, LagProof, Apache 2.0. Use the actual shift of
the conditional variance and a variable bound inside the lag system. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open S45 MeasureTheory Matrix LagFinal
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

def lagCost (C A G : ℝ) :=
  let Kz := G + 2*A^3
  let Kν := G + 2*A^2
  let M := G + A
  let K1 := Kz * A + Kν * A ^ 2 + 2 * (A * C * M + M * A ^ 2)
  C * K1 + 2 * C ^ 2 * (1 + sumConst G A * forcingConst G A) +
    4 * C ^ 2 * forcingConst G A + 1

def perturbCost (A G : ℝ) := 2 * G * A + (G ^ 2 + 2) * A

def lagGuard (C A G t : ℝ) : Prop :=
  logFactor t ^ 2 * Real.sqrt t <
    min (1 / (4 * C ^ 2 * contractConst G A + 1)) ((1 / (C * perturbCost A G + 1)) ^ 2)

set_option maxHeartbeats 1500000 in
theorem Inputs.lag_bounds {P Ω : Type} [Fintype P] [DecidableEq P]
    [MeasurableSpace Ω] {C A t B v : ℝ} {Λplus Wstar : Form P} {s : State P}
    (T : Inputs C A t B v s Λplus Wstar)
    (hguard : lagGuard C A (envelope C A * B) t)
    (hProw : rowNorm (s.P t) ≤ C * logFactor t)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Finset P) (ξ : P → Ω → ℝ)
    (hLaw : ∀ x ∈ S, MomentLaw μ v B (ξ x)) :
    let C' := lagCost C A (envelope C A * B)
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ B * Real.sqrt v) →
      arrayA2sq S (fun i x => lagInc t s x (z x) i) ≤
        C' * logFactor t ^ 2 * power t delta) ∧
    (∀ i, ‖∑ x ∈ S, ∫ ω, lagInc t s x (ξ x ω) i ∂μ‖ ≤
      C' * (logFactor t * (power t (2 * beta) + Real.sqrt t) +
        logFactor t ^ 2 * power t (delta / 2))) := by

  have hC := T.constant
  have hpre := T.pre
  have hA := T.positive
  have hCpos : 0 < C := one_pos.trans_le hC
  set G := envelope C A * B with hGdef
  have hG : 0 ≤ G := T.env_pos.le
  let G1 := G
  have hG1 : 0 ≤ G1 := hG
  set fc := forcingConst G A with hfcdef
  set cc := contractConst G A with hccdef
  set sc := sumConst G A with hscdef
  have hfc : 0 ≤ fc := by rw [hfcdef]; unfold forcingConst; positivity
  have hcc : 0 ≤ cc := by rw [hccdef]; unfold contractConst; positivity
  have hsc : 0 ≤ sc := by rw [hscdef]; unfold sumConst; positivity
  set Kp : ℝ := 2 * G * A + (G ^ 2 + 2) * A with hKpdef
  have hKp : 0 ≤ Kp := by rw [hKpdef]; positivity
  set Kz : ℝ := G1 + 2 * A ^ 3 with hKzdef
  set Kν : ℝ := G1 + 2 * A ^ 2 with hKνdef
  set M : ℝ := G1 + A with hMdef
  have hKz : 0 ≤ Kz := by rw [hKzdef]; positivity
  have hKν : 0 ≤ Kν := by rw [hKνdef]; positivity
  have hM : 0 ≤ M := by rw [hMdef]; positivity
  set K1 : ℝ := Kz * A + Kν * A ^ 2 + 2 * (A * C * M + M * A ^ 2) with hK1def
  have hK1 : 0 ≤ K1 := by rw [hK1def]; positivity
  set Cfin : ℝ := C * K1 + 2 * C ^ 2 * (1 + sc * fc) + 4 * C ^ 2 * fc + 1 with hCfindef
  have hCfin1 : C * K1 ≤ Cfin := by
    rw [hCfindef]; have : 0 ≤ 2 * C ^ 2 * (1 + sc * fc) := by positivity
    nlinarith [sq_nonneg C]
  have hCfin2 : 2 * C ^ 2 * (1 + sc * fc) ≤ Cfin := by
    rw [hCfindef]; have : 0 ≤ C * K1 := by positivity
    nlinarith [sq_nonneg C]
  have hCfin3 : 4 * C ^ 2 * fc ≤ Cfin := by
    rw [hCfindef]
    have : 0 ≤ C * K1 := by positivity
    have : 0 ≤ 2 * C ^ 2 * (1 + sc * fc) := by positivity
    linarith
  have ht : 0 < t := hpre.scale.1
  have htle : t ≤ 1 := hpre.scale.2.le
  have hcaps := And.intro T.rows.1 T.rows.2.1
  have hsqrt0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsqrt1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr htle
  have hlogF1 : 1 ≤ logFactor t := by
    unfold logFactor
    have : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
    linarith
  set L : ℝ := C * logFactor t with hLdef
  have hL : 0 ≤ L := by rw [hLdef]; positivity
  have hγ : ∀ x (ζ : ℝ), |ζ| ≤ B * Real.sqrt v →
      ‖gamma t s x ζ‖ ≤ G ∧ 1 + ((ζ : ℂ) + t * s.r x) * s.g x x ≠ 0 :=
    fun x ζ hζ => (T.pathwise x hζ).symm
  have hb : 0 ≤ B * Real.sqrt v := mul_nonneg (zero_le_one.trans T.size) (Real.sqrt_nonneg _)
  have hl3 : logFactor t ^ 2 * Real.sqrt t <
      min (1 / (4 * C ^ 2 * cc + 1)) ((1 / (C * Kp + 1)) ^ 2) := hguard
  have hsmall : 2 * L ^ 2 * (cc * Real.sqrt t) ≤ 1 / 2 := by
    have h := lt_of_lt_of_le hl3 (min_le_left _ _)
    have hx0 : 0 ≤ logFactor t ^ 2 * Real.sqrt t := by positivity
    have hden : 0 < 4 * C ^ 2 * cc + 1 := by positivity
    rw [lt_div_iff₀ hden] at h
    have heq : 2 * L ^ 2 * (cc * Real.sqrt t) =
        2 * C ^ 2 * cc * (logFactor t ^ 2 * Real.sqrt t) := by rw [hLdef]; ring
    rw [heq]
    nlinarith
  have hpert : L * (2 * G * Real.sqrt (Real.sqrt t) * A + (G ^ 2 + 2) * Real.sqrt t * A) < 1 := by
    have h := lt_of_lt_of_le hl3 (min_le_right _ _)
    have hy0 : 0 ≤ logFactor t * Real.sqrt (Real.sqrt t) := by positivity
    have hd : 0 < C * Kp + 1 := by positivity
    have hy : logFactor t * Real.sqrt (Real.sqrt t) < 1 / (C * Kp + 1) := by
      have hsq : (logFactor t * Real.sqrt (Real.sqrt t)) ^ 2 < (1 / (C * Kp + 1)) ^ 2 := by
        rw [mul_pow, sqrt_sqrt_sq ht.le]; exact h
      exact (pow_lt_pow_iff_left₀ hy0 (by positivity) (by norm_num)).1 hsq
    have htle' : t ≤ Real.sqrt t := by
      calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.le).symm
        _ ≤ Real.sqrt t * 1 := mul_le_mul_of_nonneg_left hsqrt1 hsqrt0
        _ = Real.sqrt t := mul_one _
    have hsq_le : Real.sqrt t ≤ Real.sqrt (Real.sqrt t) := Real.sqrt_le_sqrt htle'
    have hbound : 2 * G * Real.sqrt (Real.sqrt t) * A + (G ^ 2 + 2) * Real.sqrt t * A ≤
        Kp * Real.sqrt (Real.sqrt t) := by
      rw [hKpdef]
      have : (G ^ 2 + 2) * Real.sqrt t * A ≤ (G ^ 2 + 2) * Real.sqrt (Real.sqrt t) * A := by
        gcongr
      nlinarith
    rw [lt_div_iff₀ hd] at hy
    calc L * (2 * G * Real.sqrt (Real.sqrt t) * A + (G ^ 2 + 2) * Real.sqrt t * A)
        ≤ L * (Kp * Real.sqrt (Real.sqrt t)) := mul_le_mul_of_nonneg_left hbound hL
      _ = C * Kp * (logFactor t * Real.sqrt (Real.sqrt t)) := by rw [hLdef]; ring
      _ < 1 := by nlinarith
  refine ⟨?_, ?_⟩
  · -- pathwise square-array bound
    intro z hz
    have hcore := lag_core C A G L t s Λplus Wstar S z hC hA hG hL ht htle hpre hProw hcaps _ hb hγ
      hz hpert hsmall
    calc arrayA2sq S (fun i x => lagInc t s x (z x) i) ≤ 4 * L ^ 2 * (fc * power t delta) :=
          hcore.2.1
      _ = (4 * C ^ 2 * fc) * logFactor t ^ 2 * power t delta := by rw [hLdef]; ring
      _ ≤ Cfin * logFactor t ^ 2 * power t delta := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
          exact mul_le_mul_of_nonneg_right hCfin3 (sq_nonneg _)
  · -- signed conditional mean
    intro i
    have hinputs : ∀ x ∈ S,
        ‖(∫ ω, gamma t s x (ξ x ω) ∂μ) + s.z t x * (1 - s.K t x x)⁻¹‖ ≤ Kz * t ∧
        ‖∫ ω, gamma t s x (ξ x ω) ∂μ‖ ≤ M * Real.sqrt t * power t beta ∧
        ‖(∫ ω, gamma t s x (ξ x ω) ^ 2 ∂μ) - (1 - s.K t x x)⁻¹‖ ≤ Kν * Real.sqrt t := by
      intro x hx
      have hm := T.statistics μ x _ (hLaw x hx)
      exact gamma_mean_inputs t A G1 s x _ _ ht htle hA.le hG1 (hcaps.1 x).1
        (hcaps.1 x).2.2.2 hpre.K_cap
        (hm.centered.trans (mul_le_mul_of_nonneg_right T.cost ht.le))
        (hm.second.trans (mul_le_mul_of_nonneg_right T.cost hsqrt0))
    set R : ℝ := 2 * L ^ 2 * (1 + sc * fc) * power t (delta / 2) with hRdef
    have hpd0 : 0 ≤ power t (delta / 2) := Real.rpow_nonneg ht.le _
    have hR : 0 ≤ R := by rw [hRdef]; positivity
    have hpd : power t (delta / 2) ^ 2 = power t delta := by
      rw [LagSupport.lag_power_sq_eq ht]; ring_nf
    have hRsq : L ^ 2 * (sc * (4 * L ^ 2 * (fc * power t delta))) ≤ R ^ 2 := by
      have hx : sc * fc ≤ (1 + sc * fc) ^ 2 := by nlinarith [mul_nonneg hsc hfc]
      have hpd' : 0 ≤ power t delta := Real.rpow_nonneg ht.le _
      calc L ^ 2 * (sc * (4 * L ^ 2 * (fc * power t delta)))
          = (4 * L ^ 4 * power t delta) * (sc * fc) := by ring
        _ ≤ (4 * L ^ 4 * power t delta) * (1 + sc * fc) ^ 2 :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = R ^ 2 := by rw [hRdef, ← hpd]; ring
    have hmean := lag_mean_core μ C A G L t Kz Kν M R s Λplus Wstar S ξ hC hA hG hL ht htle
      hM hKz hKν hR hpre hProw hcaps _ hb hγ hpert hsmall hRsq
      (fun x hx => (hLaw x hx).measurable) (fun x hx => (hLaw x hx).bounded)
      (fun x hx => (hinputs x hx).1) (fun x hx => (hinputs x hx).2.1)
      (fun x hx => (hinputs x hx).2.2) i
    refine hmean.trans ?_
    have hb0 : 0 ≤ power t (2 * beta) := Real.rpow_nonneg ht.le _
    have hX0 : 0 ≤ logFactor t * (power t (2 * beta) + Real.sqrt t) := by positivity
    have hY0 : 0 ≤ logFactor t ^ 2 * power t (delta / 2) := by positivity
    have hlead : L * ((Kz * A + Kν * A ^ 2) * Real.sqrt t +
        2 * (A * C * M + M * A ^ 2) * power t (2 * beta)) ≤
        (C * K1) * (logFactor t * (power t (2 * beta) + Real.sqrt t)) := by
      have ha : 0 ≤ Kz * A + Kν * A ^ 2 := by positivity
      have hb : 0 ≤ 2 * (A * C * M + M * A ^ 2) := by positivity
      have hin : (Kz * A + Kν * A ^ 2) * Real.sqrt t +
          2 * (A * C * M + M * A ^ 2) * power t (2 * beta) ≤
          K1 * (power t (2 * beta) + Real.sqrt t) := by
        rw [hK1def]
        nlinarith [mul_nonneg ha hb0, mul_nonneg hb hsqrt0]
      calc L * ((Kz * A + Kν * A ^ 2) * Real.sqrt t +
            2 * (A * C * M + M * A ^ 2) * power t (2 * beta))
          ≤ L * (K1 * (power t (2 * beta) + Real.sqrt t)) := mul_le_mul_of_nonneg_left hin hL
        _ = (C * K1) * (logFactor t * (power t (2 * beta) + Real.sqrt t)) := by
            rw [hLdef]; ring
    have hRe : R = (2 * C ^ 2 * (1 + sc * fc)) * (logFactor t ^ 2 * power t (delta / 2)) := by
      rw [hRdef, hLdef]; ring
    rw [hRe]
    calc L * ((Kz * A + Kν * A ^ 2) * Real.sqrt t +
          2 * (A * C * M + M * A ^ 2) * power t (2 * beta)) +
          (2 * C ^ 2 * (1 + sc * fc)) * (logFactor t ^ 2 * power t (delta / 2))
        ≤ (C * K1) * (logFactor t * (power t (2 * beta) + Real.sqrt t)) +
          (2 * C ^ 2 * (1 + sc * fc)) * (logFactor t ^ 2 * power t (delta / 2)) :=
          add_le_add hlead le_rfl
      _ ≤ Cfin * (logFactor t * (power t (2 * beta) + Real.sqrt t)) +
          Cfin * (logFactor t ^ 2 * power t (delta / 2)) :=
          add_le_add (mul_le_mul_of_nonneg_right hCfin1 hX0)
            (mul_le_mul_of_nonneg_right hCfin2 hY0)
      _ = Cfin * (logFactor t * (power t (2 * beta) + Real.sqrt t) +
          logFactor t ^ 2 * power t (delta / 2)) := by ring

end AndersonAC.AgentS45.Logarithmic
