module

public import General.ConcreteTraceInverse
public import General.ConcreteTraceLocal

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Adapted from Yao Xu, AgentS78/Construction/TileCoreA3b (Apache 2.0).
A logarithmic trace bound for single and split ports for all well-formed sequences satisfying the
prefix estimates. At the final prospective update we need estimates
only for the state just before the update. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve.Trace
open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators

/-- Operator norm bound from TileCoreA3, Apache 2.0. -/
private theorem entry_le_l2 {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ 𝕜) (i : ι) (k : κ) : ‖A i k‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single k (1 : 𝕜))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le
    ((EuclideanSpace.equiv ι 𝕜).symm (A *ᵥ (EuclideanSpace.single k (1 : 𝕜)))) i
  convert this using 2
  simp


/-- At distances at most C/t² the exponential costs at most a factor two.
At longer distances we can retain the weaker rate t³/C. -/
theorem fill_near {t C z r : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hc : 2 ≤ C) (hr : 0 ≤ r) (hz : z ≤ 1)
    (hfar : C * S45.power t (-2) < r →
      z ≤ C / Real.sqrt t * Real.exp (-t * r / C)) :
    z ≤ C / Real.sqrt t * Real.exp (-t ^ 3 * r / C) := by
  have hc' : 0 < C := by linarith
  have ht1 : t ≤ 1 := by linarith
  rcases lt_or_ge (C * S45.power t (-2)) r with h|h
  · apply (hfar h).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hc'.le
    apply mul_le_mul_of_nonneg_right _ hr
    exact neg_le_neg (pow_le_of_le_one ht.le ht1 (by norm_num : (3:ℕ) ≠ 0))
  · have hrt : t ^ 3 * r ≤ C * t := by
      apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t ^ 3)).trans_eq
      change t^3 * (C * t ^ (-(2:ℝ))) = C * t
      rw [Real.rpow_neg ht.le, Real.rpow_two]
      field_simp
    have hexp : 1 / 2 ≤ Real.exp (-t ^ 3 * r / C) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have hd : t ^ 3 * r / C ≤ t := (div_le_iff₀' hc').mpr hrt
      rw [neg_mul, neg_div]
      linarith
    have hcoef : 2 ≤ C / Real.sqrt t := (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr
      (by linarith [Real.sqrt_le_one.mpr ht1])
    exact hz.trans ((show (1:ℝ) = 2 * (1/2) by norm_num).le.trans
      (mul_le_mul hcoef hexp (by norm_num) (by positivity)))

structure BeforeStep {I : Type} [Fintype I] [DecidableEq I]
    (a : S45.LiveState I) (r : I → ℂ) (t C : ℝ) (dist : I → I → ℝ) : Prop where
  symmetric : (a.state r).g.IsSymm
  ward : (a.state r).ward t
  contraction : ‖(a.state r).K t‖ ≤ 3 / 4
  raw : ∀ i, ‖(a.state r).rawLag i‖ ≤ 2 * (1 + C ^ 2) * S45.power t S45.beta
  rows : ∀ i, (a.state r).fourthRow t Finset.univ i ≤ S45.rowCap t
  lag : ∀ i, ‖(a.state r).lag t i‖ ≤ 1
  far : ∀ i j : a.live, C * S45.power t (-2) < dist i.val j.val →
    ‖(a.state r).h t i j‖ ≤ C / Real.sqrt t * Real.exp (-t * dist i.val j.val / C)

set_option maxHeartbeats 2400000 in
theorem sequence_tail (d : ℕ) (C : ℝ) (hC : 1 ≤ C) (hC₂ : 2 ≤ C)
    (hCdim : 5 + 6 * (d : ℝ) ≤ C) :
    ∃ c_tail > 0, ∃ t0 > 0, ∀ (I : Type) [Fintype I] [DecidableEq I]
      (c : S45.Sequence I) (r : I → ℂ) (dist : I → I → ℝ) (res : Finset I) (t : ℝ),
      0 < t → t < t0 → t ≤ 1/2 →
      S45.ShellBounds d C dist → c.wellFormed t r →
      (∀ u, ‖r u‖ ≤ C ∧ 1 / C ≤ (r u).im ∧ (r u).im ≤ C) →
      (∀ k < c.length, |c.scalar k| ≤ 2 * C * S45.logFactor t^2 * Real.sqrt t) →
      (∀ k < c.length, BeforeStep (c.state k) r t C dist) →
      S45.TraceTails c t C c_tail r res dist := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let B : ℝ := 2 * (1 + C ^ 2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have hCB : C ≤ B := by dsimp [B]; nlinarith
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  obtain ⟨Ri, hRi, c_inv, hc_inv, t0_del, ht0_del, ht0_del_le, hdel⟩ :=
    step_delete_inverse_decay d C hC
  obtain ⟨t0_schur, ht0_schur, ht0_schur_le, hschur⟩ := exists_schur_den_scale C hC
  let c_tail : ℝ := min (1 / (2 * B)) (c_inv / 2)
  have hc_tail : 0 < c_tail := lt_min (by positivity) (by positivity)
  have hc_tail_2B : c_tail ≤ 1 / (2 * B) := min_le_left _ _
  have hc_tail_inv : c_tail ≤ c_inv / 2 := min_le_right _ _
  have hc_tail_1 : c_tail ≤ 1 := by
    have h1 : 1 / (2 * B) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hcB2 : 2 * c_tail ≤ 1 / B := by
    have := mul_le_mul_of_nonneg_left hc_tail_2B (by norm_num : (0 : ℝ) ≤ 2)
    have heq : 2 * (1 / (2 * B)) = 1 / B := by field_simp
    linarith
  have hcB : c_tail ≤ 1 / B := by linarith
  have hcinv2 : 2 * c_tail ≤ c_inv := by linarith
  obtain ⟨t0_abs, ht0_abs, hcost⟩ :=
    trace_limits (12 * B) B (S45.power c_tail (-(d:ℝ))) Ri
      (by positivity) hBpos.le (Real.rpow_nonneg hc_tail.le _) hRi.le
  let t0 : ℝ := min t0_del (min t0_schur t0_abs)
  have ht0 : 0 < t0 := lt_min ht0_del (lt_min ht0_schur ht0_abs)
  have ht0_le : t0 ≤ 1 := (min_le_left _ _).trans ht0_del_le
  refine ⟨c_tail, hc_tail, t0, ht0, ?_⟩
  intro I _ _ c r dist res t ht htt ht₂ hshell hc_wf hbroad hscalar hstate
  have ht1 : t ≤ 1 := htt.le.trans ht0_le
  have htt_del : t < t0_del := lt_of_lt_of_le htt (min_le_left _ _)
  have htt_schur : t < t0_schur :=
    lt_of_lt_of_le htt ((min_le_right _ _).trans (min_le_left _ _))
  have htt_abs : t < t0_abs :=
    lt_of_lt_of_le htt ((min_le_right _ _).trans (min_le_right _ _))
  let G := 12 * B * S45.logFactor t^2
  have hL : 0 < S45.logFactor t := zero_lt_one.trans_le (Anderson.LogLoss.at_small ht ht1).1
  have hGpos : 0 < G := by dsimp [G]; positivity
  obtain ⟨ht_AJ,ht_AL,ht_Arow,ht_Alag⟩ := hcost t ht htt_abs
  let A_J : ℝ := (2 * G + G ^ 2 + 4) * B ^ 2
  let A_L : ℝ := B ^ 2 * (2 * G + G ^ 2 + 2 * B) * B ^ 2
  let A_row : ℝ := 2 * (4 * (1 + G) ^ 3 * G * B ^ 3 * S45.power c_tail (-(d : ℝ)))
  let A_lag : ℝ := Ri * ((G + 4 * B) * B + (2 * G + G ^ 2 + 4) * B ^ 3 * S45.power c_tail (-(d : ℝ))) *
    (B * S45.power c_tail (-(d : ℝ)))
  have hpow_ct : 0 < S45.power c_tail (-(d : ℝ)) := Real.rpow_pos_of_pos hc_tail _
  have hAJ_pos : 0 ≤ A_J := by dsimp [A_J]; positivity
  have hAL_pos : 0 ≤ A_L := by dsimp [A_L]; positivity
  have hArow_pos : 0 ≤ A_row := by dsimp [A_row, S45.power]; positivity
  have hAlag_pos : 0 ≤ A_lag := by dsimp [A_lag, S45.power]; positivity
  have hshellB : S45.ShellBounds d B dist := ShellBounds_mono hshell hCB
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hEC_J : 2 + 1 ≤ C := by linarith
  have hEC_row : (4 + 3 * (d : ℝ)) + 1 ≤ C := by linarith
  have hEC_lag : (3 + 6 * (d : ℝ)) + 1 ≤ C := by linarith
  have hstep_all : ∀ s < c.length, ∀ z, c.pivot s = some z →
      (∀ i u, ‖c.stepJ t r s i u‖ ≤
        S45.power t (-C) * Real.exp (-c_tail * t ^ 3 * (dist i z + dist u z))) ∧
      (∀ i u, i ≠ u → |c.stepL t r s i u| ≤
        S45.power t (-C) * Real.exp (-c_tail * t ^ 3 * (dist i z + dist u z))) ∧
      (∀ i, ‖c.stepLag t r s i‖ ≤
        S45.power t (-C) * Real.exp (-c_tail * t ^ 3 * dist i z)) ∧
      (∀ i, |c.stepRow t r Finset.univ s i| + |c.stepRow t r res s i| ≤
        S45.power t (-C) * Real.exp (-c_tail * t ^ 3 * dist i z)) := by
    intro s hs_lt z hpiv
    let a := c.state s
    have hstate_s : c.state s = a := rfl
    let b := c.state (s + 1)
    let ξ := c.scalar s
    let amb := a.ambient r
    let sk := a.state r
    have ha_wf_c : (c.state s).g = S45.mask (c.state s).live (c.state s).g := hc_wf.1 s hs_lt.le
    have hrel_c : S45.StepRel t r (c.state s) b z ξ := by
      have h := hc_wf.2 s hs_lt
      simpa [hpiv] using h
    have hrel : S45.StepRel t r a b z ξ := hstate_s ▸ hrel_c
    let z_live : a.live := ⟨z, hrel.pivot_live⟩
    have hξ_bound : |ξ| ≤ 2 * C * S45.logFactor t^2 * Real.sqrt t := hscalar s hs_lt
    have Hs := hstate s hs_lt
    have hshell_sk : S45.ShellBounds d C (fun u v : a.live => dist u.val v.val) :=
      poly_shell_subtype hshell a.live
    have hsym_sk : sk.g.IsSymm := Hs.symmetric
    have hward_sk : sk.ward t := Hs.ward
    have hp_sk : ∀ u : a.live, 1 / C ≤ sk.p u ∧ sk.p u ≤ C :=
      fun u => (hbroad u.val).2
    have hr_sk : ∀ u : a.live, ‖sk.r u‖ ≤ C := fun u => (hbroad u.val).1
    have hK_sk : ‖sk.K t‖ ≤ 3 / 4 := Hs.contraction
    have hraw_sk : ∀ u : a.live, ‖sk.rawLag u‖ ≤ B * S45.power t S45.beta := Hs.raw
    have hKne_sk : 1 - sk.K t z_live z_live ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      have hh := (entry_le_l2 (sk.K t) z_live z_live).trans hK_sk
      rw [← heq, norm_one] at hh
      norm_num at hh
    have hrow_sk : ∀ u : a.live, sk.fourthRow t Finset.univ u ≤ S45.rowCap t := Hs.rows
    have hlag_sk : ∀ u : a.live, ‖sk.lag t u‖ ≤ 1 := Hs.lag
    have hfar_sk : ∀ u v : a.live, C * S45.power t (-2) < dist u.val v.val →
        ‖sk.h t u v‖ ≤ C / Real.sqrt t * Real.exp (-t * dist u.val v.val / C) := Hs.far
    obtain ⟨hden_sk, hγ_sk, hnew_unit, hnew_P⟩ :=
      hdel a.live t sk (fun u v => dist u.val v.val) z_live ξ
        ht htt_del hshell_sk hsym_sk hward_sk hp_sk hr_sk hK_sk hraw_sk hrow_sk
        hfar_sk hξ_bound
    change ‖S45.gamma t sk z_live ξ‖ ≤ G at hγ_sk
    have hentry_sk := poly_entry_small t sk ht ht1 hrow_sk
    have hv1 : S45.power t (1 / 4) ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
    have hsmall_sk (u v : a.live) : ‖sk.h t u v‖ ≤ 1 := (hentry_sk u v).trans hv1
    have hweak_sk (u v : a.live) :
        ‖sk.h t u v‖ ≤ C / Real.sqrt t * Real.exp (-t ^ 3 * dist u.val v.val / C) :=
      fill_near ht ht₂ hC₂ (hshell.nonneg _ _) (hsmall_sk u v) (hfar_sk u v)
    have hweakB_sk (u v : a.live) :
        ‖sk.h t u v‖ ≤ B / Real.sqrt t * Real.exp (-t ^ 3 * dist u.val v.val / B) :=
      (hweak_sk u v).trans (poly_decay_constant hCpos hCB ht (by positivity)
        (hshell.nonneg u.val v.val))
    have hsmall_amb (u v : I) : ‖amb.h t u v‖ ≤ 1 :=
      amb_h_norm_le a r t (fun _ _ => 1) (fun _ _ => zero_le_one) hsmall_sk u v
    have hdec_amb (u v : I) :
        ‖amb.h t u v‖ ≤ B / Real.sqrt t * Real.exp (-t ^ 3 * dist u v / B) :=
      amb_h_norm_le a r t (fun u v => B / Real.sqrt t * Real.exp (-t ^ 3 * dist u v / B))
        (fun _ _ => by positivity) hweakB_sk u v
    obtain ⟨_, _, hp_piv, hq_piv, hK_piv, hF_piv, hγ_piv⟩ :=
      amb_at_pivot a r t hrel.pivot_live ξ
    have hγ_amb : ‖S45.gamma t amb z ξ‖ ≤ G := by rw [hγ_piv]; exact hγ_sk
    have hKxx_norm : ‖sk.K t z_live z_live‖ ≤ 3 / 4 :=
      (entry_le_l2 (sk.K t) z_live z_live).trans hK_sk
    have hKinv_sk : ‖(1 - sk.K t z_live z_live)⁻¹‖ ≤ 4 :=
      norm_inv_one_sub_le_four (sk.K t z_live z_live) hKxx_norm
    have hKinv_amb : ‖(1 - amb.K t z z)⁻¹‖ ≤ 4 := by rw [hK_piv]; exact hKinv_sk
    have hexp_bound (u v : I) :
        Real.exp (-t ^ 3 * (dist u z + dist v z) / B) ≤
          Real.exp (-c_tail * t ^ 3 * (dist u z + dist v z)) := by
      apply Real.exp_le_exp.mpr
      have hd_uv : 0 ≤ dist u z + dist v z :=
        add_nonneg (hshell.nonneg u z) (hshell.nonneg v z)
      have h1 : c_tail * (t ^ 3 * (dist u z + dist v z)) ≤
          (1 / B) * (t ^ 3 * (dist u z + dist v z)) :=
        mul_le_mul_of_nonneg_right hcB (mul_nonneg (by positivity : 0 ≤ t ^ 3) hd_uv)
      have h2 : -t ^ 3 * (dist u z + dist v z) / B =
          -((1 / B) * (t ^ 3 * (dist u z + dist v z))) := by ring
      have h3 : -c_tail * t ^ 3 * (dist u z + dist v z) =
          -(c_tail * (t ^ 3 * (dist u z + dist v z))) := by ring
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i u
      have hstepJ : ‖c.stepJ t r s i u‖ ≤ ‖S45.Jinc t amb z ξ i u‖ := by
        unfold S45.Sequence.stepJ
        rw [hpiv, hstate_s]
        by_cases hi : i ∈ b.live <;> by_cases hu' : u ∈ b.live <;>
          simp [S45.mask, S45.pad, S45.restrict, b, amb, a, ξ, hi, hu']
      have hJ1 := poly_Jinc_factor hGpos.le hsmall_amb hγ_amb hKinv_amb i u
      have hJ2 := poly_two_factor_exp ht ht1 hBpos hshell.symmetric hdec_amb i z u
      have habs := absorb_const_into_power ht ht1 hAJ_pos ht_AJ hEC_J
      calc ‖c.stepJ t r s i u‖
          ≤ ‖S45.Jinc t amb z ξ i u‖ := hstepJ
        _ ≤ (2 * G + G ^ 2 + 4) * (B ^ 2 * S45.power t (-2) *
              Real.exp (-t ^ 3 * (dist i z + dist u z) / B)) :=
            hJ1.trans (mul_le_mul_of_nonneg_left hJ2 (by positivity))
        _ = (A_J * S45.power t (-2)) *
              Real.exp (-t ^ 3 * (dist i z + dist u z) / B) := by
            dsimp [A_J]; ring
        _ ≤ S45.power t (-C) *
              Real.exp (-c_tail * t ^ 3 * (dist i z + dist u z)) :=
            mul_le_mul habs (hexp_bound i u) (Real.exp_nonneg _)
              (Real.rpow_nonneg ht.le _)
    · intro i u hiu
      by_cases hlive_iu : i ∈ b.live ∧ u ∈ b.live
      swap
      · have h0 : c.stepL t r s i u = 0 := by
          unfold S45.Sequence.stepL
          rw [hpiv]
          rcases not_and_or.mp hlive_iu with hi | hu'
          · have hi' : i ∉ (c.state (s + 1)).live := hi
            simp [S45.mask, S45.pad, hi']
          · have hu'' : u ∉ (c.state (s + 1)).live := hu'
            simp [S45.mask, S45.pad, hu'']
        rw [h0, abs_zero]
        dsimp [S45.power]; positivity
      have hp_amb : ∀ w, w ∈ b.live → |amb.p w| ≤ B := by
        intro w _
        have hbw := hbroad w
        have hp1 : 0 ≤ amb.p w := le_trans (by positivity) hbw.2.1
        rw [abs_of_nonneg hp1]
        exact hbw.2.2.trans hCB
      have hpivot_amb : |amb.p z / (amb.q z - amb.p z * amb.F t z z)| ≤ 2 * B := by
        rw [hp_piv, hq_piv, hF_piv]
        obtain ⟨_, _, hp3_s, _, hp5_s⟩ := hschur t ht htt_schur
        have hqp_z : |sk.q z_live - sk.p z_live| ≤ 1 / (2 * C) := by
          have him : sk.q z_live - sk.p z_live = (sk.rawLag z_live).im := by
            simp [S45.State.q, S45.State.p, S45.State.rawLag]
          rw [him]
          exact (Complex.abs_im_le_norm _).trans ((hraw_sk z_live).trans hp3_s)
        have hq_lo : 1 / (2 * C) ≤ sk.q z_live := by
          have hp_lo := (hp_sk z_live).1
          have hqp_lo := (abs_le.mp hqp_z).1
          have hdiv2 : 1 / C - 1 / (2 * C) = 1 / (2 * C) := by ring
          linarith
        have hFzz : sk.F t z_live z_live ≤ Real.sqrt t :=
          F_diag_le_sqrt_of_row_cap ht ht1 sk z_live (hrow_sk z_live)
        have hpF_z : sk.p z_live * sk.F t z_live z_live ≤ 1 / (4 * C) := by
          have h1 : sk.p z_live * sk.F t z_live z_live ≤ C * Real.sqrt t :=
            mul_le_mul (hp_sk z_live).2 hFzz (by simp [S45.State.F, S45.entryAbsSquare]) hCpos.le
          have h2 : C * Real.sqrt t ≤ C * (4 * (3 * C) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hp5_s.le hCpos.le
          have h3 : C * (4 * (3 * C) ^ 2)⁻¹ = 1 / (36 * C) := by field_simp; ring
          have h4 : 1 / (36 * C) ≤ 1 / (4 * C) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          linarith
        have hden_lo : 1 / (4 * C) ≤ sk.q z_live - sk.p z_live * sk.F t z_live z_live := by
          have : 1 / (2 * C) - 1 / (4 * C) = 1 / (4 * C) := by ring
          linarith
        have hden_pos : 0 < sk.q z_live - sk.p z_live * sk.F t z_live z_live :=
          lt_of_lt_of_le (by positivity) hden_lo
        have hp_pos : 0 ≤ sk.p z_live := le_trans (by positivity) (hp_sk z_live).1
        rw [abs_div, abs_of_nonneg hp_pos, abs_of_pos hden_pos]
        calc sk.p z_live / (sk.q z_live - sk.p z_live * sk.F t z_live z_live)
            ≤ C / (1 / (4 * C)) :=
              div_le_div₀ hCpos.le (hp_sk z_live).2 (by positivity) hden_lo
          _ = 4 * C ^ 2 := by field_simp
          _ ≤ 2 * B := by dsimp [B]; linarith
      have hstepL_le : |c.stepL t r s i u| ≤ |S45.Linc t amb z ξ i u| := by
        unfold S45.Sequence.stepL
        rw [hpiv, hstate_s]
        by_cases hi : i ∈ b.live <;> by_cases hu' : u ∈ b.live <;>
          simp [S45.mask, S45.pad, S45.restrict, b, amb, a, ξ, hi, hu']
      by_cases hi_s : i ∈ S45.survivors z
      · by_cases hu_s : u ∈ S45.survivors z
        · have hne_sub : (⟨i, hi_s⟩ : S45.survivors z) ≠ ⟨u, hu_s⟩ :=
            fun h => hiu (congrArg Subtype.val h)
          have hLinc_eq : |S45.Linc t amb z ξ i u| =
              |S45.Ledge t amb z ξ ⟨i, hi_s⟩ ⟨u, hu_s⟩| := by
            simp [S45.Linc, S45.pad, S45.laplacian, hi_s, hu_s, hne_sub]
          have hL1 := poly_Ledge_factor hBpos.le hGpos.le (by positivity : 0 ≤ 2 * B)
            hsmall_amb hγ_amb hpivot_amb ⟨i, hi_s⟩ ⟨u, hu_s⟩ (hp_amb i hlive_iu.1)
            (hp_amb u hlive_iu.2)
          have hL2 := poly_two_factor_exp ht ht1 hBpos hshell.symmetric hdec_amb i z u
          have habs := absorb_const_into_power ht ht1 hAL_pos ht_AL hEC_J
          calc |c.stepL t r s i u|
              ≤ |S45.Ledge t amb z ξ ⟨i, hi_s⟩ ⟨u, hu_s⟩| := hstepL_le.trans_eq hLinc_eq
            _ ≤ B ^ 2 * (2 * G + G ^ 2 + 2 * B) *
                  (B ^ 2 * S45.power t (-2) *
                    Real.exp (-t ^ 3 * (dist i z + dist u z) / B)) :=
                hL1.trans (mul_le_mul_of_nonneg_left hL2 (by positivity))
            _ = (A_L * S45.power t (-2)) *
                  Real.exp (-t ^ 3 * (dist i z + dist u z) / B) := by
                dsimp [A_L]; ring
            _ ≤ S45.power t (-C) *
                  Real.exp (-c_tail * t ^ 3 * (dist i z + dist u z)) :=
                mul_le_mul habs (hexp_bound i u) (Real.exp_nonneg _)
                  (Real.rpow_nonneg ht.le _)
        · have h0 : S45.Linc t amb z ξ i u = 0 := by simp [S45.Linc, S45.pad, hi_s, hu_s]
          rw [h0, abs_zero] at hstepL_le
          exact hstepL_le.trans (by dsimp [S45.power]; positivity)
      · have h0 : S45.Linc t amb z ξ i u = 0 := by simp [S45.Linc, S45.pad, hi_s]
        rw [h0, abs_zero] at hstepL_le
        exact hstepL_le.trans (by dsimp [S45.power]; positivity)
    · intro i
      by_cases hi_b : i ∈ b.live
      · have hi_er : i ∈ a.live.erase z := hrel.survivors ▸ hi_b
        have hi_a : i ∈ a.live := Finset.mem_of_mem_erase hi_er
        let e_step := stepLiveEquiv hrel.pivot_live hrel.survivors
        have hi_surv : (⟨i, hi_a⟩ : a.live) ∈ S45.survivors z_live :=
          (e_step ⟨i, hi_b⟩).property
        have hlag_b : (b.state r).lag t ⟨i, hi_b⟩ =
            (S45.deleteState t sk z_live ξ).lag t ⟨⟨i, hi_a⟩, hi_surv⟩ := by
          have hre := stepRel_state_eq_reindex hrel
          rw [hre]
          exact reindex_lag e_step (S45.deleteState t sk z_live ξ) t hnew_unit ⟨i, hi_b⟩
        have hstepLag_eq : c.stepLag t r s i = S45.lagInc t sk z_live ξ ⟨i, hi_a⟩ := by
          unfold S45.Sequence.stepLag
          rw [hstate_s]
          simp only [b, a, hi_b, ↓reduceIte, S45.LiveState.ambientLag, hi_a, ↓reduceDIte]
          rw [hlag_b]
          simp [S45.lagInc, hi_surv, sk, a]
        have hunit_sk : IsUnit (1 - sk.K t) :=
          (Units.oneSub (sk.K t) (by linarith : ‖sk.K t‖ < 1)).isUnit
        have hraw_z : ‖sk.rawLag z_live‖ ≤ B := by
          have hpowβ1 : S45.power t S45.beta ≤ 1 :=
            Real.rpow_le_one ht.le ht1 (by norm_num [S45.beta, S45.delta])
          nlinarith [hraw_sk z_live]
        have hshellB_sk : S45.ShellBounds d B (fun u v : a.live => dist u.val v.val) :=
          poly_shell_subtype hshellB a.live
        have hlagInc := poly_lagInc_bound ht ht1 hB hGpos.le hRi hc_tail hc_tail_1 hcB2 hcinv2
          hshellB_sk hsym_sk hunit_sk hKne_sk hKinv_sk hden_sk hγ_sk hraw_z hlag_sk
          hsmall_sk hweakB_sk hnew_unit hnew_P ⟨i, hi_a⟩
        have habs := absorb_const_into_power ht ht1 hAlag_pos ht_Alag hEC_lag
        rw [hstepLag_eq]
        calc ‖S45.lagInc t sk z_live ξ ⟨i, hi_a⟩‖
            ≤ (A_lag * S45.power t (-(3 + 6 * (d : ℝ)))) *
                Real.exp (-c_tail * t ^ 3 * dist i z) := by
              simpa [A_lag, mul_assoc] using hlagInc
          _ ≤ S45.power t (-C) * Real.exp (-c_tail * t ^ 3 * dist i z) :=
              mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
      · have h0 : c.stepLag t r s i = 0 := by simp [S45.Sequence.stepLag, b, hi_b]
        rw [h0, norm_zero]
        dsimp [S45.power]; positivity
    · intro i
      have hsmall_amb_c : ∀ u v, ‖((c.state s).ambient r).h t u v‖ ≤ 1 := by
        rw [hstate_s]; exact hsmall_amb
      have hdec_amb_c : ∀ u v, ‖((c.state s).ambient r).h t u v‖ ≤
          B / Real.sqrt t * Real.exp (-t ^ 3 * dist u v / B) := by
        rw [hstate_s]; exact hdec_amb
      have hγ_amb_c : ‖S45.gamma t ((c.state s).ambient r) z ξ‖ ≤ G := by
        rw [hstate_s]; exact hγ_amb
      have h1 := poly_row_step_bound ht ht1 hBpos hGpos.le hc_tail hc_tail_1 hcB
        hshellB ha_wf_c hrel_c hsmall_amb_c hdec_amb_c hγ_amb_c Finset.univ i
      have h2 := poly_row_step_bound ht ht1 hBpos hGpos.le hc_tail hc_tail_1 hcB
        hshellB ha_wf_c hrel_c hsmall_amb_c hdec_amb_c hγ_amb_c res i
      have habs := absorb_const_into_power ht ht1 hArow_pos ht_Arow hEC_row
      calc |c.stepRow t r Finset.univ s i| + |c.stepRow t r res s i|
          ≤ (A_row * S45.power t (-(4 + 3 * (d : ℝ)))) *
              Real.exp (-c_tail * t ^ 3 * dist i z) := by
            have hsum := add_le_add h1 h2
            dsimp [A_row]
            linarith
        _ ≤ S45.power t (-C) * Real.exp (-c_tail * t ^ 3 * dist i z) :=
            mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
  exact ⟨fun s hs z hpz => (hstep_all s hs z hpz).1,
    fun s hs z hpz => (hstep_all s hs z hpz).2.1,
    fun s hs z hpz => (hstep_all s hs z hpz).2.2.1,
    fun s hs z hpz => (hstep_all s hs z hpz).2.2.2⟩

end AndersonAC.AgentS45.NoReserve.Trace
