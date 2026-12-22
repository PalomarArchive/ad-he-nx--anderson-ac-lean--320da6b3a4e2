module

public import General.JTable
public import AndersonAC.S45.LaplacianBoundsProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Adapted from Yao Xu, LaplacianBoundsProof (Apache 2.0).
The signed calculation uses the scalar estimates with the actual variance.
The deterministic stacks are valid up to the enlarged pathwise bound. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open S45 MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

def lapSmall (C : ℝ) :=
  C + 2 * (1 + C ^ 2) + C * (C + 2 * (1 + C ^ 2)) ^ 2

def lapCost (C A G : ℝ) :=
  let m0 : ℝ := G + 2 * (1 + C ^ 2)
  let q0 : ℝ := G + 2 * C * (2 * (1 + C ^ 2) + C * (C + 2 * (1 + C ^ 2)) ^ 2)
  let K : ℝ := G ^ 2 + 2 * C ^ 2
  let Cmean : ℝ := (2 * C ^ 3 * m0 + 2 * C ^ 2 * A * m0) * (2 * C ^ 2) + 4 * C ^ 4 * A * q0
  let c2 : ℝ := 3 * ((2 * C * G) ^ 2 * (A * C ^ 2) + (2 * C ^ 2 * G * A) ^ 2 +
    (C ^ 2 * K) ^ 2 * (4 * A ^ 2))
  let c1 : ℝ := 3 * ((2 * C * G) ^ 2 * (A * C ^ 2 * C ^ 2) + (2 * C ^ 2 * G * A) ^ 2 * A +
    (C ^ 2 * K) ^ 2 * (4 * A ^ 3))
  let C2D : ℝ := c2 * (2 * C ^ 2)
  let C1D : ℝ := c1 * (2 * C ^ 2)
  let CW : ℝ := C2D + C * (2 / 3) * C1D + C * (1 / 3) * C2D
  Cmean + C2D + C1D + CW + 1

set_option maxHeartbeats 2200000 in
theorem Inputs.laplacian_bounds {P Ω : Type} [Fintype P] [DecidableEq P]
    [MeasurableSpace Ω] {C A t L v : ℝ} {Λplus Wstar : Form P} {s : State P}
    (T : Inputs C A t L v s Λplus Wstar)
    (hcut : lapSmall C * power t S45.beta ≤ 1 / (4*C))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Finset P) (ξ : P → Ω → ℝ)
    (hlaw : ∀ x ∈ S, MomentLaw μ v L (ξ x)) :
    let C' := lapCost C A (envelope C A * L)
    formAbsLe (qform (∑ x ∈ S, ∫ ω, Linc t s x (ξ x ω) ∂μ))
      (qform (s.D t)) (C' * power t S45.beta) ∧
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ L * Real.sqrt v) → ∀ f : P → ℝ,
      (∑ x ∈ S, l2sq (Linc t s x (z x) *ᵥ f)) ≤
        C' * power t (delta / 2) * qform (s.D t) f ∧
      (∑ x ∈ S, l1 (Linc t s x (z x) *ᵥ f)^2) ≤ C' / t * qform (s.D t) f ∧
      (∑ x ∈ S, Wstar (Linc t s x (z x) *ᵥ f)) ≤
        C' * power t (delta / 2) * qform (s.D t) f ∧
      (∀ x ∈ S, neutral (Linc t s x (z x) *ᵥ f))) := by

  have hC := T.constant
  have hp := T.pre
  have hA := T.positive
  let G := envelope C A * L
  have hG : 0 < G := T.env_pos
  have hCpos : 0 < C := by linarith
  have hC0 : 0 ≤ C := hCpos.le
  let Ksm : ℝ := C + 2 * (1 + C ^ 2) + C * (C + 2 * (1 + C ^ 2)) ^ 2
  have hKsm : 0 < Ksm := by positivity
  let m0 : ℝ := G + 2 * (1 + C ^ 2)
  let q0 : ℝ := G + 2 * C * (2 * (1 + C ^ 2) + C * (C + 2 * (1 + C ^ 2)) ^ 2)
  let K : ℝ := G ^ 2 + 2 * C ^ 2
  let Cmean : ℝ := (2 * C ^ 3 * m0 + 2 * C ^ 2 * A * m0) * (2 * C ^ 2) + 4 * C ^ 4 * A * q0
  let c2 : ℝ := 3 * ((2 * C * G) ^ 2 * (A * C ^ 2) + (2 * C ^ 2 * G * A) ^ 2 +
    (C ^ 2 * K) ^ 2 * (4 * A ^ 2))
  let c1 : ℝ := 3 * ((2 * C * G) ^ 2 * (A * C ^ 2 * C ^ 2) + (2 * C ^ 2 * G * A) ^ 2 * A +
    (C ^ 2 * K) ^ 2 * (4 * A ^ 3))
  let C2D : ℝ := c2 * (2 * C ^ 2)
  let C1D : ℝ := c1 * (2 * C ^ 2)
  let CW : ℝ := C2D + C * (2 / 3) * C1D + C * (1 / 3) * C2D
  have hm0 : 0 < m0 := by positivity
  have hq0 : 0 < q0 := by positivity
  have hK : 0 < K := by positivity
  have hCmean : 0 ≤ Cmean := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc1 : 0 ≤ c1 := by positivity
  have hC2D : 0 ≤ C2D := by positivity
  have hC1D : 0 ≤ C1D := by positivity
  have hCW : 0 ≤ CW := by positivity
  have ht : 0 < t := hp.scale.1
  have ht1 : t < 1 := hp.scale.2
  have hβ0 : 0 < power t S45.beta := Real.rpow_pos_of_pos ht _
  have hβ1 : power t S45.beta ≤ 1 :=
    Real.rpow_le_one ht.le ht1.le (by norm_num [S45.beta, delta])
  have hτ0 : 0 < power t (delta / 2) := Real.rpow_pos_of_pos ht _
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le

  have hKsmt : Ksm * power t S45.beta ≤ 1 / (4*C) := hcut
  have htβ := t_le_power_beta ht ht1.le
  have hsmall : C * power t S45.beta ≤ 1 / 2 := by
    have h1 : C * power t S45.beta ≤ Ksm * power t S45.beta := by
      apply mul_le_mul_of_nonneg_right _ hβ0.le
      have k1 : 0 ≤ 2 * (1 + C ^ 2) := by positivity
      have k2 : 0 ≤ C * (C + 2 * (1 + C ^ 2)) ^ 2 := by positivity
      dsimp [Ksm]; linarith
    have h2 : 1 / (4 * C) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsmallq : 2 * (1 + C ^ 2) * power t S45.beta ≤ 1 / (4 * C) := by
    have : 2 * (1 + C ^ 2) * power t S45.beta ≤ Ksm * power t S45.beta := by
      apply mul_le_mul_of_nonneg_right _ hβ0.le
      have k1 : 0 ≤ 2 * (1 + C ^ 2) := by positivity
      have k2 : 0 ≤ C * (C + 2 * (1 + C ^ 2)) ^ 2 := by positivity
      dsimp [Ksm]; linarith
    linarith
  have hsmallt : C * (C + 2 * (1 + C ^ 2)) ^ 2 * t ≤ 1 / (4 * C) := by
    have h1 : C * (C + 2 * (1 + C ^ 2)) ^ 2 * t ≤
        C * (C + 2 * (1 + C ^ 2)) ^ 2 * power t S45.beta :=
      mul_le_mul_of_nonneg_left htβ (by positivity)
    have h2 : C * (C + 2 * (1 + C ^ 2)) ^ 2 * power t S45.beta ≤ Ksm * power t S45.beta := by
      apply mul_le_mul_of_nonneg_right _ hβ0.le
      have k1 : 0 ≤ 2 * (1 + C ^ 2) := by positivity
      have k2 : 0 ≤ C * (C + 2 * (1 + C ^ 2)) ^ 2 := by positivity
      dsimp [Ksm]; linarith
    linarith
  have hopA := T.rows.2.1
  have hrowA : ∀ i, (∑ j, s.F t i j) ≤ A := fun i => (T.rows.1 i).2.2.1
  have hdiagA : ∀ i, ‖s.h t i i‖ ≤ A * Real.sqrt t := fun i => (T.rows.1 i).2.2.2
  have hh : ‖s.h t‖ ≤ C / Real.sqrt t :=
    ward_h_operator_bound s t C ht hCpos hp.symmetric hp.ward (fun i => (hp.broad i).2.1)
  have hp0 : ∀ i, 0 ≤ s.p i := fun i => le_trans (by positivity) (hp.broad i).2.1
  have hpC : ∀ i, s.p i ≤ C := fun i => (hp.broad i).2.2
  have hhsym := h_symm_of_prestate t C Λplus Wstar s hp
  have hmax := F_le_power_half t s ht ht1.le hp.row_cap
  have hEle : ∀ f, energyF (s.F t) f ≤ 2 * C ^ 2 * qform (s.D t) f :=
    fun f => F_energy_le_D_of_prestate t C Λplus Wstar s hC hp f
  have hqD : ∀ f, 0 ≤ qform (s.D t) f := hp.kernel.2.1
  refine ⟨?_, ?_⟩
  · -- the mean
    intro f
    have hx : ∀ x ∈ S, (∀ᵐ ω ∂μ, ‖gamma t s x (ξ x ω)‖ ≤ G) ∧
        ‖∫ ω, gamma t s x (ξ x ω) ∂μ‖ ≤ m0 * Real.sqrt t * power t S45.beta ∧
        |∫ ω, (‖gamma t s x (ξ x ω)‖ ^ 2 - cx t s x) ∂μ| ≤ q0 * power t S45.beta := by
      intro x hxS
      have hb : ∀ᵐ ω ∂μ, ‖gamma t s x (ξ x ω)‖ ≤ G := by
        filter_upwards [(hlaw x hxS).bounded] with ω hw
        exact (T.pathwise x hw).2
      have hmeas : Measurable (fun ω => gamma t s x (ξ x ω)) := by
        have hξ := (hlaw x hxS).measurable
        unfold gamma
        fun_prop
      have hs := (T.statistics μ x _ (hlaw x hxS)).norm_second.trans
        (mul_le_mul_of_nonneg_right T.cost (Real.sqrt_nonneg _))
      have hc := deletion_c_close_to_one_of_prestate t C Λplus Wstar s hC
        hsmall hsmallq hsmallt hp x
      refine ⟨hb,?_,rho_integral_close μ G
        (2 * C * (2 * (1 + C ^ 2) + C * (C + 2 * (1 + C ^ 2)) ^ 2)) t
        (fun ω => gamma t s x (ξ x ω)) (cx t s x) hG.le hmeas hb hs hc ht ht1.le⟩
      exact (T.mean μ x _ (hlaw x hxS)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show G ≤ m0 by dsimp [m0]; nlinarith) hsqrt.le) hβ0.le)
    have hsum : (∑ x ∈ S, ∫ ω, Linc t s x (ξ x ω) ∂μ) =
        ∑ x ∈ S, laplacian (edgeG t s x (∫ ω, gamma t s x (ξ x ω) ∂μ)
          (∫ ω, (‖gamma t s x (ξ x ω)‖ ^ 2 - cx t s x) ∂μ)) := by
      apply Finset.sum_congr rfl; intro x hxS
      exact integral_Linc μ t s x (ξ x) (hlaw x hxS).measurable G hG.le (hx x hxS).1
    rw [hsum]
    have hmb := mean_bound_det t C A (A * Real.sqrt t) (C / Real.sqrt t)
      (m0 * Real.sqrt t * power t S45.beta) (q0 * power t S45.beta) Λplus Wstar s S
      (fun x => ∫ ω, gamma t s x (ξ x ω) ∂μ)
      (fun x => ∫ ω, (‖gamma t s x (ξ x ω)‖ ^ 2 - cx t s x) ∂μ) f hC hA.le
      (by positivity) (by positivity) (by positivity) hp hrowA hdiagA hh
      (fun x hxS => (hx x hxS).2.1) (fun x hxS => (hx x hxS).2.2)
    refine hmb.trans ?_
    have hE := hEle f
    have hE0 := energyF_nonneg (s.F t) (F_nonneg t s) f
    have hq := hqD f
    have hcoef : 2 * C ^ 2 * (C / Real.sqrt t) * (m0 * Real.sqrt t * power t S45.beta) +
        2 * C ^ 2 * (m0 * Real.sqrt t * power t S45.beta) * (A * Real.sqrt t) ≤
        (2 * C ^ 3 * m0 + 2 * C ^ 2 * A * m0) * power t S45.beta := by
      have e1 : 2 * C ^ 2 * (C / Real.sqrt t) * (m0 * Real.sqrt t * power t S45.beta) =
          2 * C ^ 3 * m0 * power t S45.beta := by
        field_simp
      have e2 : 2 * C ^ 2 * (m0 * Real.sqrt t * power t S45.beta) * (A * Real.sqrt t) =
          2 * C ^ 2 * A * m0 * power t S45.beta * t := by
        rw [show 2 * C ^ 2 * (m0 * Real.sqrt t * power t S45.beta) * (A * Real.sqrt t) =
          2 * C ^ 2 * A * m0 * power t S45.beta * Real.sqrt t ^ 2 by ring, hsq]
      rw [e1, e2]
      have : 0 ≤ 2 * C ^ 2 * A * m0 * power t S45.beta := by positivity
      linarith only [mul_le_of_le_one_right this ht1.le]
    calc _ ≤ (2 * C ^ 3 * m0 + 2 * C ^ 2 * A * m0) * power t S45.beta *
          (2 * C ^ 2 * qform (s.D t) f) +
          4 * C ^ 4 * A * (q0 * power t S45.beta) * qform (s.D t) f := by
          gcongr
      _ = Cmean * power t S45.beta * qform (s.D t) f := by dsimp [Cmean]; ring
      _ ≤ (Cmean + C2D + C1D + CW + 1) * power t S45.beta * qform (s.D t) f := by
          gcongr; linarith
  · -- the deterministic stacks
    intro z hz f
    have hrw : ∀ x, Linc t s x (z x) = laplacian (edgeG t s x (gamma t s x (z x))
        (‖gamma t s x (z x)‖ ^ 2 - cx t s x)) := fun x => Linc_eq_laplacian_edgeG t s x (z x)
    have ha : ∀ x ∈ S, ‖gamma t s x (z x)‖ ≤ G := fun x hxS =>
      (T.pathwise x (hz x hxS)).2
    have hb : ∀ x ∈ S, |‖gamma t s x (z x)‖ ^ 2 - cx t s x| ≤ K := by
      intro x hxS
      obtain ⟨hc0, hc1⟩ := cx_bounds t C Λplus Wstar s hC hsmall hsmallq hsmallt hp x
      have hg := ha x hxS
      have hsq' : ‖gamma t s x (z x)‖ ^ 2 ≤ G ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hg 2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖gamma t s x (z x)‖]
    obtain ⟨hl2, hl1⟩ := det_stacks t C G K A (A * Real.sqrt t) (C / Real.sqrt t)
      (A * power t (delta / 2)) (power t (delta / 2)) s S
      (fun x => gamma t s x (z x)) (fun x => ‖gamma t s x (z x)‖ ^ 2 - cx t s x) f
      hC0 hG.le hK.le hA.le hτ0.le (by positivity) hp0 hpC hhsym hrowA hdiagA hopA hh hmax
      ha hb
    simp only [← hrw] at hl2 hl1
    have hE := hEle f
    have hE0 := energyF_nonneg (s.F t) (F_nonneg t s) f
    have hq := hqD f
    -- l2 stack
    have hL2 : (∑ x ∈ S, l2sq (Linc t s x (z x) *ᵥ f)) ≤
        C2D * power t (delta / 2) * qform (s.D t) f := by
      refine hl2.trans ?_
      have hcoef : 3 * ((2 * C * G) ^ 2 * (A * power t (delta / 2) * C ^ 2) +
          (2 * C ^ 2 * G * (A * Real.sqrt t)) ^ 2 * power t (delta / 2) +
          (C ^ 2 * K) ^ 2 * (4 * A ^ 2 * power t (delta / 2))) ≤
          c2 * power t (delta / 2) := by
        have e : (2 * C ^ 2 * G * (A * Real.sqrt t)) ^ 2 = (2 * C ^ 2 * G * A) ^ 2 * t := by
          rw [show (2 * C ^ 2 * G * (A * Real.sqrt t)) ^ 2 =
            (2 * C ^ 2 * G * A) ^ 2 * Real.sqrt t ^ 2 by ring, hsq]
        rw [e]
        have : 0 ≤ (2 * C ^ 2 * G * A) ^ 2 * power t (delta / 2) := by positivity
        dsimp [c2]
        linarith only [mul_le_of_le_one_right this ht1.le]
      calc _ ≤ c2 * power t (delta / 2) * energyF (s.F t) f :=
            mul_le_mul_of_nonneg_right hcoef hE0
        _ ≤ c2 * power t (delta / 2) * (2 * C ^ 2 * qform (s.D t) f) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ = _ := by dsimp [C2D]; ring
    -- l1 stack
    have hL1 : (∑ x ∈ S, l1 (Linc t s x (z x) *ᵥ f) ^ 2) ≤ C1D / t * qform (s.D t) f := by
      refine hl1.trans ?_
      have hcoef : 3 * ((2 * C * G) ^ 2 * (A * (C / Real.sqrt t) ^ 2 * C ^ 2) +
          (2 * C ^ 2 * G * (A * Real.sqrt t)) ^ 2 * A + (C ^ 2 * K) ^ 2 * (4 * A ^ 3)) ≤
          c1 / t := by
        have e1 : (C / Real.sqrt t) ^ 2 = C ^ 2 / t := by rw [div_pow, hsq]
        have e2 : (2 * C ^ 2 * G * (A * Real.sqrt t)) ^ 2 = (2 * C ^ 2 * G * A) ^ 2 * t := by
          rw [show (2 * C ^ 2 * G * (A * Real.sqrt t)) ^ 2 =
            (2 * C ^ 2 * G * A) ^ 2 * Real.sqrt t ^ 2 by ring, hsq]
        rw [e1, e2]
        have hinv : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
        have htinv : t ≤ 1 / t := by rw [le_div_iff₀ ht]; nlinarith only [ht1,ht]
        dsimp [c1]
        have ha1 : 0 ≤ (2 * C ^ 2 * G * A) ^ 2 * A := by positivity
        have ha2 : 0 ≤ (C ^ 2 * K) ^ 2 * (4 * A ^ 3) := by positivity
        have e3 : (2 * C * G) ^ 2 * (A * (C ^ 2 / t) * C ^ 2) =
            (2 * C * G) ^ 2 * (A * C ^ 2 * C ^ 2) * (1 / t) := by ring
        have e4 : c1 / t = 3 * ((2 * C * G) ^ 2 * (A * C ^ 2 * C ^ 2) * (1 / t) +
            (2 * C ^ 2 * G * A) ^ 2 * A * (1 / t) + (C ^ 2 * K) ^ 2 * (4 * A ^ 3) * (1 / t)) := by
          dsimp [c1]; ring
        rw [e3]
        rw [show 3 * ((2 * C * G) ^ 2 * (A * C ^ 2 * C ^ 2) + (2 * C ^ 2 * G * A) ^ 2 * A +
            (C ^ 2 * K) ^ 2 * (4 * A ^ 3)) / t = 3 * ((2 * C * G) ^ 2 * (A * C ^ 2 * C ^ 2) *
            (1 / t) + (2 * C ^ 2 * G * A) ^ 2 * A * (1 / t) + (C ^ 2 * K) ^ 2 * (4 * A ^ 3) *
            (1 / t)) by ring]
        have h1 : (2 * C ^ 2 * G * A) ^ 2 * t * A ≤ (2 * C ^ 2 * G * A) ^ 2 * A * (1 / t) := by
          rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left htinv ha1
        have h2 : (C ^ 2 * K) ^ 2 * (4 * A ^ 3) ≤ (C ^ 2 * K) ^ 2 * (4 * A ^ 3) * (1 / t) := by
          exact le_mul_of_one_le_right (by positivity) hinv
        linarith only [h1,h2]
      calc _ ≤ c1 / t * energyF (s.F t) f := mul_le_mul_of_nonneg_right hcoef hE0
        _ ≤ c1 / t * (2 * C ^ 2 * qform (s.D t) f) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ = _ := by dsimp [C1D]; ring
    -- dual stack
    have hneu : ∀ x ∈ S, neutral (Linc t s x (z x) *ᵥ f) :=
      fun x _ => Linc_neutral t s x (z x) hp.symmetric f
    have hW := wstar_stack C t (C1D / t * qform (s.D t) f)
      (C2D * power t (delta / 2) * qform (s.D t) f) (power t (delta / 2)) Wstar S
      (fun x => Linc t s x (z x) *ᵥ f) hC0 ht.le hτ0 hp.dual_fourier hneu hL2 hL1
    have hτsq : t * ((power t (delta / 2)) ^ 2)⁻¹ ≤ 1 := by
      have : t ≤ (power t (delta / 2)) ^ 2 := by
        show t ≤ (t ^ (delta / 2)) ^ 2
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
        calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
          _ ≤ t ^ (delta / 2 * ((2 : ℕ) : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_ge ht ht1.le; norm_num [delta]
      rw [mul_inv_le_iff₀ (by positivity)]; linarith
    have hLW : (∑ x ∈ S, Wstar (Linc t s x (z x) *ᵥ f)) ≤
        CW * power t (delta / 2) * qform (s.D t) f := by
      refine hW.trans ?_
      have e : C * t * (2 / 3 * power t (delta / 2) * (C1D / t * qform (s.D t) f) +
          1 / 3 * ((power t (delta / 2)) ^ 2)⁻¹ *
            (C2D * power t (delta / 2) * qform (s.D t) f)) =
          C * (2 / 3) * C1D * power t (delta / 2) * qform (s.D t) f +
          C * (1 / 3) * C2D * power t (delta / 2) * qform (s.D t) f *
            (t * ((power t (delta / 2)) ^ 2)⁻¹) := by
        field_simp
      rw [e]
      have : 0 ≤ C * (1 / 3) * C2D * power t (delta / 2) * qform (s.D t) f := by positivity
      have h3 : C * (1 / 3) * C2D * power t (delta / 2) * qform (s.D t) f *
          (t * ((power t (delta / 2)) ^ 2)⁻¹) ≤
          C * (1 / 3) * C2D * power t (delta / 2) * qform (s.D t) f := by
        have hr := mul_le_mul_of_nonneg_left hτsq this
        linarith
      have hCWe : CW * power t (delta / 2) * qform (s.D t) f =
          C2D * power t (delta / 2) * qform (s.D t) f +
          C * (2 / 3) * C1D * power t (delta / 2) * qform (s.D t) f +
          C * (1 / 3) * C2D * power t (delta / 2) * qform (s.D t) f := by
        dsimp [CW]; ring
      linarith
    have hC'1 : C2D ≤ Cmean + C2D + C1D + CW + 1 := by linarith
    have hC'2 : C1D ≤ Cmean + C2D + C1D + CW + 1 := by linarith
    have hC'3 : CW ≤ Cmean + C2D + C1D + CW + 1 := by linarith
    refine ⟨?_, ?_, ?_, hneu⟩
    · refine hL2.trans ?_
      gcongr
      exact hC'1
    · refine hL1.trans ?_
      gcongr
      exact hC'2
    · refine hLW.trans ?_
      gcongr
      exact hC'3

end AndersonAC.AgentS45.Logarithmic
