module

public import General.ConcreteTraceShape
public import AndersonAC.S45.RecordsProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Adapted from Yao Xu, AgentS78/Construction/TileCoreA3b (Apache 2.0).
Bounds for the ambient and restricted local increments, including the lag after deleting a pivot. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve.Trace
open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
set_option maxHeartbeats 1500000

lemma norm_inv_one_sub_le_four (z : ℂ) (hz : ‖z‖ ≤ 3 / 4) : ‖(1 - z)⁻¹‖ ≤ 4 := by
  have htri : (1 : ℝ) ≤ ‖1 - z‖ + ‖z‖ := by
    have h1 : (1 : ℂ) = (1 - z) + z := by ring
    have h2 := norm_add_le (1 - z) z
    rw [← h1, norm_one] at h2
    exact h2
  have hlow : 1 / 4 ≤ ‖1 - z‖ := by linarith
  rw [norm_inv, ← one_div]
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hlow
  linarith

lemma amb_h_apply {P_port : Type*} [Fintype P_port] [DecidableEq P_port]
    (a : S45.LiveState P_port) (r : P_port → ℂ) (t : ℝ) (i j : P_port) :
    (a.ambient r).h t i j =
      if hi : i ∈ a.live then if hj : j ∈ a.live then
        (a.state r).h t ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  by_cases hi : i ∈ a.live <;> by_cases hj : j ∈ a.live <;>
    simp [S45.LiveState.ambient, S45.LiveState.state, S45.State.h, S45.mask, S45.pad,
      S45.restrict, hi, hj]

lemma amb_h_norm_le {P_port : Type*} [Fintype P_port] [DecidableEq P_port]
    (a : S45.LiveState P_port) (r : P_port → ℂ) (t : ℝ) (M : P_port → P_port → ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j)
    (hsk : ∀ i j : a.live, ‖(a.state r).h t i j‖ ≤ M i.val j.val) (i j : P_port) :
    ‖(a.ambient r).h t i j‖ ≤ M i j := by
  rw [amb_h_apply]
  by_cases hi : i ∈ a.live
  · by_cases hj : j ∈ a.live
    · simp only [hi, hj, ↓reduceDIte]
      exact hsk ⟨i, hi⟩ ⟨j, hj⟩
    · simp only [hi, hj, ↓reduceDIte, norm_zero]
      exact hM0 i j
  · simp only [hi, ↓reduceDIte, norm_zero]
    exact hM0 i j

lemma amb_at_pivot {P_port : Type*} [Fintype P_port] [DecidableEq P_port]
    (a : S45.LiveState P_port) (r : P_port → ℂ) (t : ℝ) {x : P_port} (hx : x ∈ a.live) (ξ : ℝ) :
    let x_live : a.live := ⟨x, hx⟩
    (a.ambient r).g x x = (a.state r).g x_live x_live ∧
    (a.ambient r).r x = (a.state r).r x_live ∧
    (a.ambient r).p x = (a.state r).p x_live ∧
    (a.ambient r).q x = (a.state r).q x_live ∧
    (a.ambient r).K t x x = (a.state r).K t x_live x_live ∧
    (a.ambient r).F t x x = (a.state r).F t x_live x_live ∧
    S45.gamma t (a.ambient r) x ξ = S45.gamma t (a.state r) x_live ξ := by
  intro x_live
  have hg : (a.ambient r).g x x = (a.state r).g x_live x_live := by
    simp [S45.LiveState.ambient, S45.LiveState.state, S45.mask, S45.pad, S45.restrict, hx, x_live]
  have hr : (a.ambient r).r x = (a.state r).r x_live := rfl
  have hp : (a.ambient r).p x = (a.state r).p x_live := rfl
  have hq : (a.ambient r).q x = (a.state r).q x_live := by
    simp [S45.State.q, hg]
  have hh : (a.ambient r).h t x x = (a.state r).h t x_live x_live := by
    simp [S45.State.h, hg]
  have hK : (a.ambient r).K t x x = (a.state r).K t x_live x_live := by
    change ((a.ambient r).h t x x) ^ 2 = ((a.state r).h t x_live x_live) ^ 2
    rw [hh]
  have hF : (a.ambient r).F t x x = (a.state r).F t x_live x_live := by
    change ‖(a.ambient r).h t x x‖ ^ 2 = ‖(a.state r).h t x_live x_live‖ ^ 2
    rw [hh]
  have hγ : S45.gamma t (a.ambient r) x ξ = S45.gamma t (a.state r) x_live ξ := by
    simp [S45.gamma, hg, hr]
  exact ⟨hg, hr, hp, hq, hK, hF, hγ⟩

lemma stepRel_amb_h_update {P_port : Type*} [Fintype P_port] [DecidableEq P_port]
    {t : ℝ} {r : P_port → ℂ} {a b : S45.LiveState P_port} {x : P_port} {ξ : ℝ}
    (ht : 0 < t) (ha_wf : a.g = S45.mask a.live a.g) (hrel : S45.StepRel t r a b x ξ)
    {i j : P_port} (hi : i ∈ b.live) (hj : j ∈ b.live) :
    (b.ambient r).h t i j =
      (a.ambient r).h t i j -
        S45.gamma t (a.ambient r) x ξ * (a.ambient r).h t i x * (a.ambient r).h t x j := by
  have hi_s : i ∈ S45.survivors x := by
    have hi' : i ∈ a.live.erase x := hrel.survivors ▸ hi
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hi', Finset.mem_univ i⟩
  have hj_s : j ∈ S45.survivors x := by
    have hj' : j ∈ a.live.erase x := hrel.survivors ▸ hj
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj', Finset.mem_univ j⟩
  have hamb_g : (a.ambient r).g = a.g := ha_wf.symm
  have hden_amb : 1 + ((ξ : ℂ) + t * (a.ambient r).r x) * (a.ambient r).g x x ≠ 0 := by
    rw [hamb_g]; exact hrel.denominator
  have hg_eq : (b.ambient r).g i j = (S45.deleteState t (a.ambient r) x ξ).g ⟨i, hi_s⟩ ⟨j, hj_s⟩ := by
    have h1 : (b.ambient r).g i j = b.g i j := by
      simp [S45.LiveState.ambient, S45.mask, S45.pad, S45.restrict, Matrix.submatrix_apply, hi, hj]
    have h2 := congrFun (congrFun hrel.update i) j
    have h3 : S45.mask b.live (fun u v => a.g u v -
        ((ξ : ℂ) + t * r x) * a.g u x * a.g x v /
          (1 + ((ξ : ℂ) + t * r x) * a.g x x)) i j =
        a.g i j - ((ξ : ℂ) + t * r x) * a.g i x * a.g x j /
          (1 + ((ξ : ℂ) + t * r x) * a.g x x) := by
      simp [S45.mask, S45.pad, S45.restrict, hi, hj]; rfl
    rw [h1, h2, h3]
    dsimp [S45.deleteState, S45.LiveState.ambient]
    rw [← ha_wf]
  have hh_eq : (b.ambient r).h t i j =
      (S45.deleteState t (a.ambient r) x ξ).h t ⟨i, hi_s⟩ ⟨j, hj_s⟩ := by
    change (Real.sqrt t : ℂ) * (b.ambient r).g i j =
      (Real.sqrt t : ℂ) * (S45.deleteState t (a.ambient r) x ξ).g ⟨i, hi_s⟩ ⟨j, hj_s⟩
    rw [hg_eq]
  rw [hh_eq]
  exact poly_h_update t (a.ambient r) x ξ ht hden_amb ⟨i, hi_s⟩ ⟨j, hj_s⟩

lemma poly_row_step_bound {P_port : Type*} [Fintype P_port] [DecidableEq P_port] {d : ℕ}
    {q : S45.Sequence P_port} {t B G c : ℝ} {r : P_port → ℂ} {dist : P_port → P_port → ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hB : 0 < B) (hG : 0 ≤ G)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcB : c ≤ 1 / B)
    (hshell : S45.ShellBounds d B dist)
    {k : ℕ} {x : P_port}
    (ha_wf : (q.state k).g = S45.mask (q.state k).live (q.state k).g)
    (hrel : S45.StepRel t r (q.state k) (q.state (k + 1)) x (q.scalar k))
    (hsmall : ∀ u v, ‖((q.state k).ambient r).h t u v‖ ≤ 1)
    (hdec : ∀ u v, ‖((q.state k).ambient r).h t u v‖ ≤
      B / Real.sqrt t * Real.exp (-t ^ 3 * dist u v / B))
    (hγ : ‖S45.gamma t ((q.state k).ambient r) x (q.scalar k)‖ ≤ G)
    (cols : Finset P_port) (i : P_port) :
    |q.stepRow t r cols k i| ≤
      (4 * (1 + G) ^ 3 * G * B ^ 3 * S45.power c (-(d : ℝ))) *
        S45.power t (-(4 + 3 * (d : ℝ))) * Real.exp (-c * t ^ 3 * dist i x) := by
  classical
  let a := q.state k
  let b := q.state (k + 1)
  let ξ := q.scalar k
  let amb := a.ambient r
  let amb1 := b.ambient r
  have hBsimp : B / Real.sqrt t ≤ B * S45.power t (-1) := poly_sqrt_inv_le ht ht1 hB.le
  have hhdec (u v : P_port) : ‖amb.h t u v‖ ≤
      (B * S45.power t (-1)) * Real.exp (-c * t ^ 3 * dist u v) := by
    have hexp_uv : Real.exp (-t ^ 3 * dist u v / B) ≤ Real.exp (-c * t ^ 3 * dist u v) := by
      apply Real.exp_le_exp.mpr
      have h1 : c * (t ^ 3 * dist u v) ≤ (1 / B) * (t ^ 3 * dist u v) :=
        mul_le_mul_of_nonneg_right hcB (mul_nonneg (by positivity : 0 ≤ t ^ 3) (hshell.nonneg u v))
      have h2 : -t ^ 3 * dist u v / B = -((1 / B) * (t ^ 3 * dist u v)) := by ring
      have h3 : -c * t ^ 3 * dist u v = -(c * (t ^ 3 * dist u v)) := by ring
      linarith
    exact (hdec u v).trans (mul_le_mul hBsimp hexp_uv (Real.exp_nonneg _)
      (mul_nonneg hB.le (Real.rpow_nonneg ht.le _)))
  by_cases hi : i ∈ b.live
  · have hstep_eq : q.stepRow t r cols k i =
        (∑ j ∈ cols ∩ b.live, (‖amb1.h t i j‖ ^ 4 - ‖amb.h t i j‖ ^ 4)) / S45.rowCap t := by
      simp [S45.Sequence.stepRow, b, amb, amb1, a, hi]
    have hcap_pos : 0 < S45.rowCap t := Real.rpow_pos_of_pos ht _
    rw [hstep_eq, abs_div, abs_of_pos hcap_pos]
    have hterm (j : P_port) (hj_mem : j ∈ cols ∩ b.live) :
        |‖amb1.h t i j‖ ^ 4 - ‖amb.h t i j‖ ^ 4| ≤
          4 * (1 + G) ^ 3 * G * ‖amb.h t i x‖ * ‖amb.h t x j‖ := by
      have hj : j ∈ b.live := (Finset.mem_inter.mp hj_mem).2
      have hupd := stepRel_amb_h_update ht ha_wf hrel hi hj
      change amb1.h t i j = amb.h t i j - S45.gamma t amb x ξ * amb.h t i x * amb.h t x j at hupd
      let d_ij := S45.gamma t amb x ξ * amb.h t i x * amb.h t x j
      have hd_norm : ‖d_ij‖ ≤ G * (‖amb.h t i x‖ * ‖amb.h t x j‖) := by
        dsimp [d_ij]
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right hγ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hd_le_G : ‖d_ij‖ ≤ G := by
        have hprod1 : ‖amb.h t i x‖ * ‖amb.h t x j‖ ≤ 1 := by
          have := mul_le_mul (hsmall i x) (hsmall x j) (norm_nonneg _) zero_le_one
          linarith
        nlinarith
      have ha_le : ‖amb.h t i j‖ ≤ 1 + G := by linarith [hsmall i j]
      have hab_le : ‖amb.h t i j - d_ij‖ ≤ 1 + G :=
        (norm_sub_le _ _).trans (by linarith [hsmall i j, hd_le_G])
      have hq := poly_quartic_difference (amb.h t i j) d_ij (1 + G) (by positivity) ha_le hab_le
      rw [← hupd] at hq
      exact hq.trans (by
        calc 4 * (1 + G) ^ 3 * ‖d_ij‖
            ≤ 4 * (1 + G) ^ 3 * (G * (‖amb.h t i x‖ * ‖amb.h t x j‖)) :=
              mul_le_mul_of_nonneg_left hd_norm (by positivity)
          _ = 4 * (1 + G) ^ 3 * G * ‖amb.h t i x‖ * ‖amb.h t x j‖ := by ring)
    have hsum_le : |∑ j ∈ cols ∩ b.live, (‖amb1.h t i j‖ ^ 4 - ‖amb.h t i j‖ ^ 4)| ≤
        4 * (1 + G) ^ 3 * G * ‖amb.h t i x‖ * (∑ j : P_port, ‖amb.h t x j‖) := by
      calc |∑ j ∈ cols ∩ b.live, (‖amb1.h t i j‖ ^ 4 - ‖amb.h t i j‖ ^ 4)|
          ≤ ∑ j ∈ cols ∩ b.live, |‖amb1.h t i j‖ ^ 4 - ‖amb.h t i j‖ ^ 4| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ cols ∩ b.live, 4 * (1 + G) ^ 3 * G * ‖amb.h t i x‖ * ‖amb.h t x j‖ :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ j : P_port, 4 * (1 + G) ^ 3 * G * ‖amb.h t i x‖ * ‖amb.h t x j‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
        _ = 4 * (1 + G) ^ 3 * G * ‖amb.h t i x‖ * (∑ j : P_port, ‖amb.h t x j‖) := by
            rw [← Finset.mul_sum]
    have hsum_xj : (∑ j : P_port, ‖amb.h t x j‖) ≤
        (B * S45.power t (-1)) * ((B * S45.power c (-(d : ℝ))) * S45.power t (-3 * (d : ℝ))) := by
      calc (∑ j : P_port, ‖amb.h t x j‖)
          ≤ ∑ j : P_port, (B * S45.power t (-1)) * Real.exp (-c * t ^ 3 * dist x j) :=
            Finset.sum_le_sum fun j _ => hhdec x j
        _ = (B * S45.power t (-1)) * (∑ j : P_port, Real.exp (-c * t ^ 3 * dist x j)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (poly_shell_poly hshell ht ht1 hc hc1 x)
            (mul_nonneg hB.le (Real.rpow_nonneg ht.le _))
    have hcap_inv : 1 / S45.rowCap t ≤ S45.power t (-2) := by
      have h1 : 1 / S45.rowCap t = S45.power t (-(1 + S45.delta)) := by
        dsimp [S45.rowCap, S45.power]
        rw [one_div, ← Real.rpow_neg ht.le]
      rw [h1]
      exact poly_mono ht ht1 (by norm_num [S45.delta])
    have hpow_comb : S45.power t (-1) * S45.power t (-1) * S45.power t (-3 * (d : ℝ)) *
        S45.power t (-2) = S45.power t (-(4 + 3 * (d : ℝ))) := by
      rw [poly_power_mul ht, poly_power_mul ht, poly_power_mul ht]
      congr 1; ring
    have hnum : |∑ j ∈ cols ∩ b.live, (‖amb1.h t i j‖ ^ 4 - ‖amb.h t i j‖ ^ 4)| ≤
        (4 * (1 + G) ^ 3 * G * B ^ 3 * S45.power c (-(d : ℝ))) *
          (S45.power t (-1) * S45.power t (-1) * S45.power t (-3 * (d : ℝ))) *
          Real.exp (-c * t ^ 3 * dist i x) := by
      calc |∑ j ∈ cols ∩ b.live, (‖amb1.h t i j‖ ^ 4 - ‖amb.h t i j‖ ^ 4)|
          ≤ 4 * (1 + G) ^ 3 * G * ‖amb.h t i x‖ * (∑ j : P_port, ‖amb.h t x j‖) := hsum_le
        _ ≤ (4 * (1 + G) ^ 3 * G * ((B * S45.power t (-1)) * Real.exp (-c * t ^ 3 * dist i x))) *
            ((B * S45.power t (-1)) * ((B * S45.power c (-(d : ℝ))) * S45.power t (-3 * (d : ℝ)))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (hhdec i x) (by positivity))
            hsum_xj
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (by dsimp [S45.power]; positivity)
        _ = _ := by ring
    rw [div_eq_mul_one_div]
    calc |∑ j ∈ cols ∩ b.live, (‖amb1.h t i j‖ ^ 4 - ‖amb.h t i j‖ ^ 4)| * (1 / S45.rowCap t)
        ≤ ((4 * (1 + G) ^ 3 * G * B ^ 3 * S45.power c (-(d : ℝ))) *
            (S45.power t (-1) * S45.power t (-1) * S45.power t (-3 * (d : ℝ))) *
            Real.exp (-c * t ^ 3 * dist i x)) * S45.power t (-2) :=
          mul_le_mul hnum hcap_inv (by dsimp [S45.rowCap, S45.power]; positivity)
            (by dsimp [S45.power]; positivity)
      _ = (4 * (1 + G) ^ 3 * G * B ^ 3 * S45.power c (-(d : ℝ))) *
          (S45.power t (-1) * S45.power t (-1) * S45.power t (-3 * (d : ℝ)) * S45.power t (-2)) *
          Real.exp (-c * t ^ 3 * dist i x) := by ring
      _ = _ := by rw [hpow_comb]
  · simp [S45.Sequence.stepRow, b, hi]
    dsimp [S45.power]; positivity

set_option maxHeartbeats 1200000 in
lemma poly_lagInc_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {t B G Ri c_inv c : ℝ} {s : S45.State ι} {dist : ι → ι → ℝ} {x : ι} {ξ : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hB : 1 ≤ B) (hG : 0 ≤ G) (hRi : 0 < Ri)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcB : 2 * c ≤ 1 / B) (hcinv : 2 * c ≤ c_inv)
    (hshell : S45.ShellBounds d B dist)
    (hsym : s.g.IsSymm) (hA : IsUnit (1 - s.K t)) (ha : 1 - s.K t x x ≠ 0)
    (hKinv : ‖(1 - s.K t x x)⁻¹‖ ≤ 4)
    (hden : 1 + ((ξ : ℂ) + t * s.r x) * s.g x x ≠ 0)
    (hγ : ‖S45.gamma t s x ξ‖ ≤ G)
    (hraw : ‖s.rawLag x‖ ≤ B)
    (hlag : ∀ l : ι, ‖s.lag t l‖ ≤ 1)
    (hsmall : ∀ a b : ι, ‖s.h t a b‖ ≤ 1)
    (hdec : ∀ a b : ι, ‖s.h t a b‖ ≤ B / Real.sqrt t * Real.exp (-t ^ 3 * dist a b / B))
    (hnew_unit : IsUnit (1 - (S45.deleteState t s x ξ).K t))
    (hnew_P : ∀ u v : S45.survivors x,
      ‖(S45.deleteState t s x ξ).P t u v‖ ≤ Ri * Real.exp (-c_inv * t ^ 3 * dist u.val v.val))
    (i : ι) :
    ‖S45.lagInc t s x ξ i‖ ≤
      (Ri * ((G + 4 * B) * B + (2 * G + G ^ 2 + 4) * B ^ 3 * S45.power c (-(d : ℝ))) *
        (B * S45.power c (-(d : ℝ)))) *
        S45.power t (-(3 + 6 * (d : ℝ))) * Real.exp (-c * t ^ 3 * dist i x) := by
  classical
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let A_f : ℝ := (G + 4 * B) * B + (2 * G + G ^ 2 + 4) * B ^ 3 * S45.power c (-(d : ℝ))
  have hAf_nn : 0 ≤ A_f := by dsimp [A_f, S45.power]; positivity
  by_cases hi : i ∈ S45.survivors x
  · have hexact := AgentS45.lag_exact_proof t s x ξ ht hsym hA ha hden hnew_unit i hi
    have hBsimp : B / Real.sqrt t ≤ B * S45.power t (-1) := poly_sqrt_inv_le ht ht1 hBpos.le
    have hU_norm (l : ι) : ‖s.U t l‖ ≤ 1 := by
      have hUeq : s.U t l = (Real.sqrt t : ℂ) * s.lag t l := by
        have h := congrFun (show s.U t = (Real.sqrt t : ℂ) • s.lag t from by
          ext u; simp [S45.State.U, S45.State.z, S45.State.lag, S45.State.P, Matrix.mulVec_smul]) l
        simpa [Pi.smul_apply, smul_eq_mul] using h
      rw [hUeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
      exact (mul_le_mul (Real.sqrt_le_one.mpr ht1) (hlag l) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have hforc (j : S45.survivors x) :
        ‖S45.forcing t s x ξ j.val‖ ≤
          A_f * S45.power t (-(2 + 3 * (d : ℝ))) * Real.exp (-(2 * c) * t ^ 3 * dist j.val x) := by
      have hjx : j.val ≠ x := (Finset.mem_erase.mp j.2).1
      have hfeq : S45.forcing t s x ξ j.val =
          -(S45.gamma t s x ξ + s.z t x / (1 - s.K t x x)) * s.K t j.val x +
            (S45.Jinc t s x ξ *ᵥ s.U t) j.val := by
        simp [S45.forcing, hjx]
      rw [hfeq]
      have hz_norm : ‖s.z t x‖ ≤ B := by
        change ‖(Real.sqrt t : ℂ) * s.rawLag x‖ ≤ B
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
        exact (mul_le_mul (Real.sqrt_le_one.mpr ht1) hraw (norm_nonneg _) zero_le_one).trans_eq
          (one_mul B)
      have hcoeff1 : ‖-(S45.gamma t s x ξ + s.z t x / (1 - s.K t x x))‖ ≤ G + 4 * B := by
        rw [norm_neg]
        refine (norm_add_le _ _).trans (add_le_add hγ ?_)
        rw [div_eq_mul_inv, norm_mul]
        have := mul_le_mul hz_norm hKinv (norm_nonneg _) hBpos.le
        linarith
      have hKjx : ‖s.K t j.val x‖ ≤
          B * S45.power t (-(2 + 3 * (d : ℝ))) * Real.exp (-(2 * c) * t ^ 3 * dist j.val x) := by
        have h1 := (poly_K_le_h hsmall j.val x).1.trans (hdec j.val x)
        have hexp1 : Real.exp (-t ^ 3 * dist j.val x / B) ≤
            Real.exp (-(2 * c) * t ^ 3 * dist j.val x) := by
          apply Real.exp_le_exp.mpr
          have hle : (2 * c) * (t ^ 3 * dist j.val x) ≤ (1 / B) * (t ^ 3 * dist j.val x) :=
            mul_le_mul_of_nonneg_right hcB (mul_nonneg (by positivity : 0 ≤ t ^ 3) (hshell.nonneg j.val x))
          have heq1 : -t ^ 3 * dist j.val x / B = -((1 / B) * (t ^ 3 * dist j.val x)) := by ring
          have heq2 : -(2 * c) * t ^ 3 * dist j.val x = -((2 * c) * (t ^ 3 * dist j.val x)) := by ring
          linarith
        have hpow1 : S45.power t (-1) ≤ S45.power t (-(2 + 3 * (d : ℝ))) :=
          poly_mono ht ht1 (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
        calc ‖s.K t j.val x‖
            ≤ (B / Real.sqrt t) * Real.exp (-t ^ 3 * dist j.val x / B) := h1
          _ ≤ (B * S45.power t (-1)) * Real.exp (-(2 * c) * t ^ 3 * dist j.val x) :=
              mul_le_mul hBsimp hexp1 (Real.exp_nonneg _) (mul_nonneg hBpos.le (Real.rpow_nonneg ht.le _))
          _ ≤ (B * S45.power t (-(2 + 3 * (d : ℝ)))) * Real.exp (-(2 * c) * t ^ 3 * dist j.val x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hBpos.le) (Real.exp_nonneg _)
          _ = _ := by ring
      have hterm1 : ‖-(S45.gamma t s x ξ + s.z t x / (1 - s.K t x x)) * s.K t j.val x‖ ≤
          ((G + 4 * B) * B) * S45.power t (-(2 + 3 * (d : ℝ))) *
            Real.exp (-(2 * c) * t ^ 3 * dist j.val x) := by
        rw [norm_mul]
        exact (mul_le_mul hcoeff1 hKjx (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hJterm (l : ι) : ‖S45.Jinc t s x ξ j.val l * s.U t l‖ ≤
          (2 * G + G ^ 2 + 4) * B ^ 2 * S45.power t (-2) *
            Real.exp (-(2 * c) * t ^ 3 * dist j.val x) *
            Real.exp (-c * t ^ 3 * dist x l) := by
        rw [norm_mul]
        have hU1 := hU_norm l
        have hJ1 := (poly_Jinc_factor hG hsmall hγ hKinv j.val l).trans
          (mul_le_mul_of_nonneg_left
            (poly_two_factor_exp ht ht1 hBpos hshell.symmetric hdec j.val x l) (by positivity))
        have hexp_split : Real.exp (-t ^ 3 * (dist j.val x + dist l x) / B) ≤
            Real.exp (-(2 * c) * t ^ 3 * dist j.val x) * Real.exp (-c * t ^ 3 * dist x l) := by
          rw [← Real.exp_add, hshell.symmetric x l]
          apply Real.exp_le_exp.mpr
          have hle1 : (2 * c) * (t ^ 3 * dist j.val x) ≤ (1 / B) * (t ^ 3 * dist j.val x) :=
            mul_le_mul_of_nonneg_right hcB (mul_nonneg (by positivity : 0 ≤ t ^ 3) (hshell.nonneg j.val x))
          have hle2 : c * (t ^ 3 * dist l x) ≤ (1 / B) * (t ^ 3 * dist l x) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity : 0 ≤ t ^ 3) (hshell.nonneg l x))
          have heq1 : -t ^ 3 * (dist j.val x + dist l x) / B =
              -((1 / B) * (t ^ 3 * dist j.val x)) + -((1 / B) * (t ^ 3 * dist l x)) := by ring
          have heq2 : -(2 * c) * t ^ 3 * dist j.val x + -c * t ^ 3 * dist l x =
              -((2 * c) * (t ^ 3 * dist j.val x)) + -(c * (t ^ 3 * dist l x)) := by ring
          linarith
        calc ‖S45.Jinc t s x ξ j.val l‖ * ‖s.U t l‖
            ≤ ‖S45.Jinc t s x ξ j.val l‖ * 1 := mul_le_mul_of_nonneg_left hU1 (norm_nonneg _)
          _ = ‖S45.Jinc t s x ξ j.val l‖ := mul_one _
          _ ≤ (2 * G + G ^ 2 + 4) * (B ^ 2 * S45.power t (-2) *
                Real.exp (-t ^ 3 * (dist j.val x + dist l x) / B)) := hJ1
          _ ≤ (2 * G + G ^ 2 + 4) * (B ^ 2 * S45.power t (-2) *
                (Real.exp (-(2 * c) * t ^ 3 * dist j.val x) * Real.exp (-c * t ^ 3 * dist x l))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_split (by dsimp [S45.power]; positivity)) (by positivity)
          _ = _ := by ring
      have hterm2 : ‖(S45.Jinc t s x ξ *ᵥ s.U t) j.val‖ ≤
          ((2 * G + G ^ 2 + 4) * B ^ 3 * S45.power c (-(d : ℝ))) *
            S45.power t (-(2 + 3 * (d : ℝ))) *
            Real.exp (-(2 * c) * t ^ 3 * dist j.val x) := by
        have hpow_comb : S45.power t (-2) * S45.power t (-3 * (d : ℝ)) =
            S45.power t (-(2 + 3 * (d : ℝ))) := by
          rw [poly_power_mul ht]; congr 1; ring
        calc ‖(S45.Jinc t s x ξ *ᵥ s.U t) j.val‖
            = ‖∑ l : ι, S45.Jinc t s x ξ j.val l * s.U t l‖ := rfl
          _ ≤ ∑ l : ι, ‖S45.Jinc t s x ξ j.val l * s.U t l‖ := norm_sum_le _ _
          _ ≤ ∑ l : ι, (2 * G + G ^ 2 + 4) * B ^ 2 * S45.power t (-2) *
                Real.exp (-(2 * c) * t ^ 3 * dist j.val x) *
                Real.exp (-c * t ^ 3 * dist x l) := Finset.sum_le_sum fun l _ => hJterm l
          _ = ((2 * G + G ^ 2 + 4) * B ^ 2 * S45.power t (-2) *
                Real.exp (-(2 * c) * t ^ 3 * dist j.val x)) *
                (∑ l : ι, Real.exp (-c * t ^ 3 * dist x l)) := (Finset.mul_sum _ _ _).symm
          _ ≤ ((2 * G + G ^ 2 + 4) * B ^ 2 * S45.power t (-2) *
                Real.exp (-(2 * c) * t ^ 3 * dist j.val x)) *
                ((B * S45.power c (-(d : ℝ))) * S45.power t (-3 * (d : ℝ))) :=
              mul_le_mul_of_nonneg_left (poly_shell_poly hshell ht ht1 hc hc1 x)
                (by dsimp [S45.power]; positivity)
          _ = ((2 * G + G ^ 2 + 4) * B ^ 3 * S45.power c (-(d : ℝ))) *
                (S45.power t (-2) * S45.power t (-3 * (d : ℝ))) *
                Real.exp (-(2 * c) * t ^ 3 * dist j.val x) := by ring
          _ = _ := by rw [hpow_comb]
      calc ‖-(S45.gamma t s x ξ + s.z t x / (1 - s.K t x x)) * s.K t j.val x +
              (S45.Jinc t s x ξ *ᵥ s.U t) j.val‖
          ≤ ‖-(S45.gamma t s x ξ + s.z t x / (1 - s.K t x x)) * s.K t j.val x‖ +
              ‖(S45.Jinc t s x ξ *ᵥ s.U t) j.val‖ := norm_add_le _ _
        _ ≤ _ := (add_le_add hterm1 hterm2).trans_eq (by dsimp [A_f]; ring)
    have hP_forc (j : S45.survivors x) :
        ‖(S45.deleteState t s x ξ).P t ⟨i, hi⟩ j * S45.forcing t s x ξ j.val‖ ≤
          (Ri * A_f * S45.power t (-(2 + 3 * (d : ℝ)))) *
            (Real.exp (-(2 * c) * t ^ 3 * dist i j.val) *
              Real.exp (-(2 * c) * t ^ 3 * dist j.val x)) := by
      rw [norm_mul]
      have hPij : ‖(S45.deleteState t s x ξ).P t ⟨i, hi⟩ j‖ ≤
          Ri * Real.exp (-(2 * c) * t ^ 3 * dist i j.val) := by
        refine (hnew_P ⟨i, hi⟩ j).trans (mul_le_mul_of_nonneg_left ?_ hRi.le)
        change Real.exp (-c_inv * t ^ 3 * dist i j.val) ≤ Real.exp (-(2 * c) * t ^ 3 * dist i j.val)
        apply Real.exp_le_exp.mpr
        have hle : (2 * c) * (t ^ 3 * dist i j.val) ≤ c_inv * (t ^ 3 * dist i j.val) :=
          mul_le_mul_of_nonneg_right hcinv
            (mul_nonneg (by positivity : 0 ≤ t ^ 3) (hshell.nonneg i j.val))
        have heq1 : -c_inv * t ^ 3 * dist i j.val = -(c_inv * (t ^ 3 * dist i j.val)) := by ring
        have heq2 : -(2 * c) * t ^ 3 * dist i j.val = -((2 * c) * (t ^ 3 * dist i j.val)) := by ring
        linarith
      exact (mul_le_mul hPij (hforc j) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hconv_surv :
        (∑ j : S45.survivors x,
          Real.exp (-(2 * c) * t ^ 3 * dist i j.val) *
            Real.exp (-(2 * c) * t ^ 3 * dist j.val x)) ≤
          Real.exp (-c * t ^ 3 * dist i x) *
            ((B * S45.power c (-(d : ℝ))) * S45.power t (-3 * (d : ℝ))) :=
      (poly_sum_subtype_le (S45.survivors x)
        (fun u => Real.exp (-(2 * c) * t ^ 3 * dist i u) * Real.exp (-(2 * c) * t ^ 3 * dist u x))
        (fun _ => by positivity)).trans (poly_convolution_sum hshell ht ht1 hc hc1 i x)
    have hrhs_bound :
        ‖((S45.deleteState t s x ξ).P t *ᵥ (fun j => S45.forcing t s x ξ j.val)) ⟨i, hi⟩‖ ≤
          (Ri * A_f * (B * S45.power c (-(d : ℝ))) *
            (S45.power t (-(2 + 3 * (d : ℝ))) * S45.power t (-3 * (d : ℝ))) *
            Real.exp (-c * t ^ 3 * dist i x)) := by
      calc ‖((S45.deleteState t s x ξ).P t *ᵥ (fun j => S45.forcing t s x ξ j.val)) ⟨i, hi⟩‖
          = ‖∑ j : S45.survivors x, (S45.deleteState t s x ξ).P t ⟨i, hi⟩ j *
              S45.forcing t s x ξ j.val‖ := rfl
        _ ≤ ∑ j : S45.survivors x,
              ‖(S45.deleteState t s x ξ).P t ⟨i, hi⟩ j * S45.forcing t s x ξ j.val‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : S45.survivors x,
              (Ri * A_f * S45.power t (-(2 + 3 * (d : ℝ)))) *
                (Real.exp (-(2 * c) * t ^ 3 * dist i j.val) *
                  Real.exp (-(2 * c) * t ^ 3 * dist j.val x)) :=
            Finset.sum_le_sum fun j _ => hP_forc j
        _ = (Ri * A_f * S45.power t (-(2 + 3 * (d : ℝ)))) *
              (∑ j : S45.survivors x,
                Real.exp (-(2 * c) * t ^ 3 * dist i j.val) *
                  Real.exp (-(2 * c) * t ^ 3 * dist j.val x)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (Ri * A_f * S45.power t (-(2 + 3 * (d : ℝ)))) *
              (Real.exp (-c * t ^ 3 * dist i x) *
                ((B * S45.power c (-(d : ℝ))) * S45.power t (-3 * (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hconv_surv (by dsimp [S45.power]; positivity)
        _ = _ := by ring
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hnorm_eq : Real.sqrt t * ‖S45.lagInc t s x ξ i‖ =
        ‖((S45.deleteState t s x ξ).P t *ᵥ (fun j => S45.forcing t s x ξ j.val)) ⟨i, hi⟩‖ := by
      have h := congrArg norm hexact
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos] using h
    have hdiv_le : ‖S45.lagInc t s x ξ i‖ ≤
        (Ri * A_f * (B * S45.power c (-(d : ℝ))) *
          (S45.power t (-(2 + 3 * (d : ℝ))) * S45.power t (-3 * (d : ℝ))) *
          Real.exp (-c * t ^ 3 * dist i x)) / Real.sqrt t := by
      rw [le_div_iff₀ hsqrt_pos, mul_comm, hnorm_eq]
      exact hrhs_bound
    have hpow_comb : S45.power t (-(2 + 3 * (d : ℝ))) * S45.power t (-3 * (d : ℝ)) *
        S45.power t (-1) = S45.power t (-(3 + 6 * (d : ℝ))) := by
      rw [poly_power_mul ht, poly_power_mul ht]; congr 1; ring
    have hsqrt_inv := poly_sqrt_inv_le ht ht1 (B := Ri * A_f * (B * S45.power c (-(d : ℝ))) *
      (S45.power t (-(2 + 3 * (d : ℝ))) * S45.power t (-3 * (d : ℝ))) *
      Real.exp (-c * t ^ 3 * dist i x)) (by dsimp [S45.power]; positivity)
    calc ‖S45.lagInc t s x ξ i‖
        ≤ _ := hdiv_le.trans hsqrt_inv
      _ = (Ri * A_f * (B * S45.power c (-(d : ℝ)))) *
            (S45.power t (-(2 + 3 * (d : ℝ))) * S45.power t (-3 * (d : ℝ)) * S45.power t (-1)) *
            Real.exp (-c * t ^ 3 * dist i x) := by ring
      _ = _ := by rw [hpow_comb]
  · simp [S45.lagInc, hi]
    dsimp [S45.power]; positivity

end AndersonAC.AgentS45.NoReserve.Trace
