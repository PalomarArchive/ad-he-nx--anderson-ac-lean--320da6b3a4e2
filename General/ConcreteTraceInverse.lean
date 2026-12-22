module

public import General.ConcreteTraceGrowth
public import General.ConcreteTraceStep
public import General.ConcreteTraceShape
public import General.InverseRows
public import General.TransferBase

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Adapted from Yao Xu, AgentS78/Construction/TileCoreA3b (Apache 2.0).
Estimate the inverse after any proposed deletion. The far-entry estimate alone suffices for this step. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve.Trace
open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
set_option maxHeartbeats 1500000

set_option maxHeartbeats 1600000 in
theorem step_delete_inverse_decay (d : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    let B : ℝ := 2 * (1 + C ^ 2)
    let G : ℝ := 12 * B
    ∃ Ri > 0, ∃ c_inv > 0, ∃ t0 > 0, t0 ≤ 1 ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℝ)
        (s : S45.State ι) (dist : ι → ι → ℝ) (x : ι) (ξ : ℝ),
        0 < t → t < t0 → S45.ShellBounds d C dist →
        s.g.IsSymm → s.ward t →
        (∀ i, 1 / C ≤ s.p i ∧ s.p i ≤ C) →
        (∀ i, ‖s.r i‖ ≤ C) →
        ‖s.K t‖ ≤ 3 / 4 →
        (∀ i, ‖s.rawLag i‖ ≤ B * S45.power t S45.beta) →
        (∀ i, s.fourthRow t Finset.univ i ≤ S45.rowCap t) →
        (∀ i j, C * S45.power t (-2) < dist i j →
          ‖s.h t i j‖ ≤ C / Real.sqrt t * Real.exp (-t * dist i j / C)) →
        |ξ| ≤ 2 * C * S45.logFactor t^2 * Real.sqrt t →
        (1 + ((ξ : ℂ) + t * s.r x) * s.g x x ≠ 0) ∧
        ‖S45.gamma t s x ξ‖ ≤ G * S45.logFactor t^2 ∧
        IsUnit (1 - (S45.deleteState t s x ξ).K t) ∧
        (∀ i j : S45.survivors x,
          ‖(S45.deleteState t s x ξ).P t i j‖ ≤
            Ri * Real.exp (-c_inv * t ^ 3 * dist i.val j.val)) := by
  intro B G
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have hCB : C ≤ B := by dsimp [B]; nlinarith
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hGpos : 0 < G := by dsimp [G]; positivity
  let R_row_F : ℝ := 2 * B ^ 2
  let M_dec : ℝ := (1 + G) * B
  let D0 : ℝ := 1 + M_dec + 2 * B + (G + B)
  have hMpos : 0 < M_dec := by dsimp [M_dec, G]; positivity
  have hD0 : 1 ≤ D0 := by dsimp [D0]; linarith
  have hMD0 : M_dec ≤ D0 := by dsimp [D0]; linarith
  have h2BD0 : 2 * B ≤ D0 := by dsimp [D0]; linarith
  have hBD0 : B ≤ D0 := by linarith
  have hGBD0 : G + B ≤ D0 := by dsimp [D0]; linarith
  have hM2B : 2 * B ≤ M_dec := by dsimp [M_dec, G]; nlinarith
  obtain ⟨Ri, hRi, c_inv, hc_inv, ti, hti, hinv⟩ :=
    AgentS45.Prefix.inverse_row_finite d D0 (7 / 8) S45.beta hD0 (by norm_num) (by norm_num)
      (by norm_num [S45.beta, S45.delta])
  obtain ⟨tg, htg, hg⟩ := inverse_limits B hBpos
  let t0 := min 1 (min ti tg)
  have ht0pos : 0 < t0 := lt_min one_pos (lt_min hti htg)
  have ht0le : t0 ≤ 1 := min_le_left _ _
  refine ⟨Ri, hRi, c_inv, hc_inv, t0, ht0pos, ht0le, ?_⟩
  intro ι _ _ t s dist x ξ ht htt hshell hsym hward hp hr hK hraw hrow hfar hξ
  have ht1 : t ≤ 1 := htt.le.trans ht0le
  have htti : t < ti := lt_of_lt_of_le htt ((min_le_right _ _).trans (min_le_left _ _))
  have httg : t < tg := lt_of_lt_of_le htt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hL,hrootSmall,hscale,hnear,hdiag⟩ := hg t ht httg
  let L := S45.logFactor t^2
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let A_schur : ℝ := (2 * (G*L) + (G*L)^2) * R_row_F
  have hApos : 0 < A_schur := by dsimp [A_schur, R_row_F]; positivity
  have hpowβ : 0 ≤ S45.power t S45.beta := Real.rpow_nonneg ht.le _
  have hpowβ1 : S45.power t S45.beta ≤ 1 :=
    Real.rpow_le_one ht.le ht1 (by norm_num [S45.beta, S45.delta])
  have hqp (i : ι) : |s.q i - s.p i| ≤ B * S45.power t S45.beta := by
    have him : s.q i - s.p i = (s.rawLag i).im := by
      simp [S45.State.q, S45.State.p, S45.State.rawLag]
    rw [him]
    exact (Complex.abs_im_le_norm _).trans (hraw i)
  have hrows (i : ι) : ∑ j, ‖s.h t i j‖ ^ 2 ≤ R_row_F := by
    have hdiag := AgentS45.ward_diag_row t s hward i
    have hqi : s.q i ≤ 2 * B := by
      have h1 := (abs_le.mp (hqp i)).2
      have h2 : s.p i ≤ B := (hp i).2.trans hCB
      nlinarith
    calc (∑ j, ‖s.h t i j‖ ^ 2)
        ≤ ∑ j, B * (s.p j * ‖s.h t i j‖ ^ 2) := by
          apply Finset.sum_le_sum
          intro j _
          have hpj : 1 / B ≤ s.p j :=
            (one_div_le_one_div_of_le hCpos hCB).trans (hp j).1
          have h1 : 1 ≤ s.p j * B := (div_le_iff₀ hBpos).mp hpj
          nlinarith [sq_nonneg ‖s.h t i j‖]
      _ = B * (∑ j, s.p j * ‖s.h t i j‖ ^ 2) := (Finset.mul_sum _ _ _).symm
      _ = B * s.q i := by rw [hdiag]
      _ ≤ R_row_F := by dsimp [R_row_F]; nlinarith
  have hstate : ‖s.g x x‖ + ‖s.r x‖ ≤ 3 * B := by
    have hrx : ‖s.r x‖ ≤ B := (hr x).trans hCB
    have hrawB : ‖s.rawLag x‖ ≤ B := (hraw x).trans (by nlinarith)
    have htri : ‖s.g x x‖ ≤ ‖s.r x‖ + ‖s.rawLag x‖ := by
      have heq : s.g x x = s.r x + s.rawLag x := by simp [S45.State.rawLag]
      rw [heq]; exact norm_add_le _ _
    linarith
  have hξB : |ξ| ≤ (3 * B * L) * Real.sqrt t :=
    hξ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 2 * C ≤ 3 * B) hLp.le) (Real.sqrt_nonneg t))
  have hBL : 3 * B ≤ 3 * B * L := le_mul_of_one_le_right (by positivity) hL
  obtain ⟨hden, hgamma⟩ := poly_gamma t (3 * B * L) s x ξ ht ht1 (by linarith)
    hrootSmall (hstate.trans hBL) hξB
  have hγ : ‖S45.gamma t s x ξ‖ ≤ G * L :=
    hgamma.trans_eq (by dsimp [G]; ring)
  have hupdate := poly_h_update t s x ξ ht hden
  have hentry := poly_entry_small t s ht ht1 hrow
  have hv : 0 ≤ S45.power t (1 / 4) := Real.rpow_nonneg ht.le _
  have hv1 : S45.power t (1 / 4) ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  have hsums := poly_K_delta_sums t s x ξ (G*L) R_row_F (S45.power t (1 / 4))
    (by dsimp [G]; positivity) (by dsimp [R_row_F]; positivity) hv hv1 hγ hsym hrows hentry hupdate
  have hδ : ‖(S45.deleteState t s x ξ).K t - S45.restrict (s.K t) (S45.survivors x)‖ ≤ 1 / 8 := by
    calc
      ‖(S45.deleteState t s x ξ).K t - S45.restrict (s.K t) (S45.survivors x)‖ ≤
          Real.sqrt ((A_schur * S45.power t (1 / 4)) * (A_schur * S45.power t (1 / 4))) :=
        AgentS45.NoReserve.norm_le_schur_test _ _ _ (by positivity) (by positivity) hsums.1 hsums.2
      _ = A_schur * S45.power t (1 / 4) := Real.sqrt_mul_self (by positivity)
      _ ≤ 1 / 8 := hscale
  have hcap : ‖(S45.deleteState t s x ξ).K t‖ ≤ 7 / 8 := by
    have htri : ‖(S45.deleteState t s x ξ).K t‖ ≤
        ‖S45.restrict (s.K t) (S45.survivors x)‖ +
          ‖(S45.deleteState t s x ξ).K t - S45.restrict (s.K t) (S45.survivors x)‖ := by
      simpa using norm_add_le (S45.restrict (s.K t) (S45.survivors x))
        ((S45.deleteState t s x ξ).K t - S45.restrict (s.K t) (S45.survivors x))
    calc
      ‖(S45.deleteState t s x ξ).K t‖ ≤ ‖s.K t‖ + 1 / 8 :=
        htri.trans (add_le_add (poly_restrict_norm _ _) hδ)
      _ ≤ 7 / 8 := by linarith
  have hnew_sym : (S45.deleteState t s x ξ).g.IsSymm := deleteState_isSymm t s x ξ hsym
  have hnew_ward : (S45.deleteState t s x ξ).ward t :=
    deleteState_ward t s x ξ ht hsym hward hden
  have hnew_ward_vec : (S45.deleteState t s x ξ).F t *ᵥ (S45.deleteState t s x ξ).p =
      (S45.deleteState t s x ξ).q := by
    ext i
    simpa [S45.State.F, S45.entryAbsSquare, Matrix.mulVec, dotProduct, mul_comm] using
      AgentS45.ward_diag_row t (S45.deleteState t s x ξ) hnew_ward i
  have hnew_qp (i : S45.survivors x) :
      |(S45.deleteState t s x ξ).q i - (S45.deleteState t s x ξ).p i| ≤
        D0 * S45.power t S45.beta := by
    have hchange : ‖(S45.deleteState t s x ξ).g i i - s.g i.val i.val‖ ≤ G * S45.power t S45.beta := by
      have hh := poly_diag_change t s ht ht1 hsym hrow x ξ (G * L) hγ (by positivity) hden i
      rw [mul_assoc] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hdiag hGpos.le)
    have htriangle : |(S45.deleteState t s x ξ).q i - (S45.deleteState t s x ξ).p i| ≤
        ‖(S45.deleteState t s x ξ).g i i - s.g i.val i.val‖ + |s.q i.val - s.p i.val| := by
      have heq : (S45.deleteState t s x ξ).q i - (S45.deleteState t s x ξ).p i =
          ((S45.deleteState t s x ξ).g i i - s.g i.val i.val).im + (s.q i.val - s.p i.val) := by
        simp [S45.State.q, S45.State.p, S45.deleteState]; ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (Complex.abs_im_le_norm _) (le_refl _))
    calc
      |(S45.deleteState t s x ξ).q i - (S45.deleteState t s x ξ).p i| ≤
          (G + B) * S45.power t S45.beta := by
        have hsum := htriangle.trans (add_le_add hchange (hqp i.val))
        linarith
      _ ≤ D0 * S45.power t S45.beta := mul_le_mul_of_nonneg_right hGBD0 hpowβ
  have hbShell := ShellBounds_mono hshell hCB
  have hfarB (i j : ι) (hij : B * S45.power t (-2) < dist i j) :
      ‖s.h t i j‖ ≤ B / Real.sqrt t * Real.exp (-t * dist i j / B) := by
    have hh : C * S45.power t (-2) < dist i j := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg ht.le _)) hij
    exact (hfar i j hh).trans (poly_decay_constant hCpos hCB ht ht.le (hshell.nonneg i j))
  have hsmall (i j : ι) : L * ‖s.h t i j‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hentry i j) hLp.le).trans hnear
  have hfarNew (i j : S45.survivors x) (hij : 2 * B * S45.power t (-2) < dist i.val j.val) :
      ‖(S45.deleteState t s x ξ).h t i j‖ ≤
        M_dec / Real.sqrt t * Real.exp (-t * dist i.val j.val / (2 * B)) := by
    have hLpos : 0 ≤ B * S45.power t (-2) := mul_nonneg hBpos.le (Real.rpow_nonneg ht.le _)
    have hdir : B * S45.power t (-2) < dist i.val j.val := by linarith
    have hh := poly_updated_decay t B s dist hbShell x ξ (t / B) (B * S45.power t (-2)) G L
      ht hBpos (by positivity) (by dsimp [G]; positivity) hγ hsmall
      (fun a b hab => by simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hfarB a b hab)
      hden i j (by simpa [mul_assoc] using hij) hdir
    have hexp : (-(t / B / 2)) * dist i.val j.val = -t * dist i.val j.val / (2 * B) := by
      have hBne : B ≠ 0 := ne_of_gt hBpos; field_simp
    rw [hexp] at hh
    simpa [M_dec, mul_div_assoc] using hh
  have hfarD0 (i j : S45.survivors x) (hij : D0 * S45.power t (-2) < dist i.val j.val) :
      ‖(S45.deleteState t s x ξ).h t i j‖ ≤
        D0 / Real.sqrt t * Real.exp (-t * dist i.val j.val / D0) := by
    have hh := hfarNew i j (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right h2BD0 (Real.rpow_nonneg ht.le _)) hij)
    have hdiv : t * dist i.val j.val / M_dec ≤ t * dist i.val j.val / (2 * B) :=
      div_le_div_of_nonneg_left (mul_nonneg ht.le (hshell.nonneg _ _)) (by positivity) hM2B
    calc
      _ ≤ M_dec / Real.sqrt t * Real.exp (-t * dist i.val j.val / (2 * B)) := hh
      _ ≤ M_dec / Real.sqrt t * Real.exp (-t * dist i.val j.val / M_dec) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          simpa only [neg_mul, neg_div] using neg_le_neg hdiv)) (by positivity)
      _ ≤ D0 / Real.sqrt t * Real.exp (-t * dist i.val j.val / D0) :=
        poly_decay_constant hMpos hMD0 ht ht.le (hshell.nonneg _ _)
  have hpD0 (i : S45.survivors x) : 1 / D0 ≤ (S45.deleteState t s x ξ).p i ∧
      (S45.deleteState t s x ξ).p i ≤ D0 := by
    change 1 / D0 ≤ s.p i.val ∧ s.p i.val ≤ D0
    have hCD0 : C ≤ D0 := hCB.trans hBD0
    exact ⟨(one_div_le_one_div_of_le hCpos hCD0).trans (hp i.val).1,
      (hp i.val).2.trans hCD0⟩
  have hsSub := poly_shell_subtype (ShellBounds_mono hshell (hCB.trans hBD0)) (S45.survivors x)
  obtain ⟨hnew_unit, _, hnew_P⟩ := hinv (S45.survivors x) t (S45.deleteState t s x ξ)
    (fun i j => dist i.val j.val) ht htti hsSub hcap hnew_sym hpD0 hnew_ward_vec
    hnew_qp hfarD0
  exact ⟨hden, hγ, hnew_unit, hnew_P⟩

end AndersonAC.AgentS45.NoReserve.Trace
