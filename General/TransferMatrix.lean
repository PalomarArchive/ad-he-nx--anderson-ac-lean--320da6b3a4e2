module

public import General.TransferBase

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu, LocalTransferProof and LocalTransferLProof,
   Apache 2.0. This variant works on arbitrary finite index types and
   concludes the four ambient estimates, with no reserve requirement. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve
open Matrix AndersonAC.S45
open scoped Matrix.Norms.L2Operator BigOperators

variable {P : Type*} [Fintype P] [DecidableEq P]
theorem matrix_transfer {ι : Type*} [Fintype ι] (len : ℕ) (pv : ℕ → Option P)
    (hinj : ∀ k l, k < len → l < len → ∀ x, pv k = some x → pv l = some x → k = l)
    (blocks : ι → Finset ℕ) (hb : ∀ k < len, ∃! T, k ∈ blocks T)
    (hsub : ∀ T, blocks T ⊆ Finset.range len) (inner tile : ι → Finset P)
    (dist : P → P → ℝ) (hdist : ∀ i j, 0 ≤ dist i j) (Cov β A u R S : ℝ) (hu : 0 ≤ u)
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hCov : 0 ≤ Cov) (hS0 : 0 ≤ S)
    (hov : ∀ i, ((Finset.univ.filter fun T => i ∈ inner T).card : ℝ) ≤ Cov)
    (htile : ∀ k < len, ∀ x, pv k = some x → ∀ T, k ∈ blocks T → x ∈ tile T)
    (hbuf : ∀ T, ∀ x ∈ tile T, ∀ i, i ∉ inner T → R ≤ dist i x)
    (hS1 : ∀ x, (∑ j, Real.exp (-u * dist j x)) ≤ S)
    (hS2 : ∀ i, (∑ x, Real.exp (-u * dist i x)) ≤ S)
    (J : ℕ → CMat P) (hnone : ∀ k < len, pv k = none → J k = 0)
    (htail : ∀ k < len, ∀ x, pv k = some x → ∀ i j,
      ‖J k i j‖ ≤ A * Real.exp (-(2 * u) * (dist i x + dist j x)))
    (hbud : ∀ T, ‖mask (inner T) (∑ k ∈ blocks T, J k)‖ ≤ β) :
    ‖∑ k ∈ Finset.range len, J k‖ ≤ Cov * β + A * Real.exp (-u * R) * S ^ 2 := by
  classical
  set JT : ι → CMat P := fun T => ∑ k ∈ blocks T, J k
  have hsplit : (∑ k ∈ Finset.range len, J k) =
      (∑ T, mask (inner T) (JT T)) + ∑ T, (JT T - mask (inner T) (JT T)) := by
    rw [← partition_sum len blocks hb hsub J, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ => by abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_mask_le inner Cov β hCov hβ hov JT hbud) ?_)
  set E := ∑ T, (JT T - mask (inner T) (JT T))
  set g : P → P → ℕ → ℝ := fun i j k => A * Real.exp (-u * R) *
    (pv k).elim 0 (fun x => Real.exp (-u * dist i x) * Real.exp (-u * dist j x))
  have hg0 : ∀ i j k, 0 ≤ g i j k := fun i j k => by
    simp only [g]; cases pv k <;> simp <;> positivity
  have hentry : ∀ i j, ‖E i j‖ ≤ ∑ k ∈ Finset.range len, g i j k := by
    intro i j
    have e1 : E i j = ∑ T, (if i ∈ inner T ∧ j ∈ inner T then 0 else JT T i j) := by
      simp only [E, Matrix.sum_apply, Matrix.sub_apply, mask_apply']
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> simp
    rw [e1, ← partition_sum len blocks hb hsub (g i j)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
    split_ifs with hin
    · rw [norm_zero]; exact Finset.sum_nonneg fun k _ => hg0 i j k
    · simp only [JT, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hkl : k < len := Finset.mem_range.1 (hsub T hk)
      cases hpv : pv k with
      | none => rw [hnone k hkl hpv]; simp [g, hpv]
      | some x =>
        have hx := htile k hkl x hpv T hk
        have hd : R ≤ dist i x + dist j x := by
          by_cases hi : i ∈ inner T
          · have hj : j ∉ inner T := fun hj => hin ⟨hi, hj⟩
            linarith [hbuf T x hx j hj, hdist i x]
          · linarith [hbuf T x hx i hi, hdist j x]
        calc ‖J k i j‖ ≤ A * Real.exp (-(2 * u) * (dist i x + dist j x)) := htail k hkl x hpv i j
          _ ≤ A * (Real.exp (-u * R) * Real.exp (-u * (dist i x + dist j x))) :=
              mul_le_mul_of_nonneg_left (exp_far hu hd) hA
          _ = g i j k := by
              simp only [g, hpv, Option.elim]
              rw [show -u * (dist i x + dist j x) = -u * dist i x + -u * dist j x by ring,
                Real.exp_add]; ring
  set X := A * Real.exp (-u * R) * S ^ 2
  have hX : 0 ≤ X := by positivity
  have hrow : ∀ i, (∑ j, ‖E i j‖) ≤ X := by
    intro i
    calc (∑ j, ‖E i j‖) ≤ ∑ j, ∑ k ∈ Finset.range len, g i j k := Finset.sum_le_sum fun j _ => hentry i j
      _ = ∑ k ∈ Finset.range len, A * Real.exp (-u * R) *
            (pv k).elim 0 (fun x => Real.exp (-u * dist i x) * ∑ j, Real.exp (-u * dist j x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [g]; cases pv k <;> simp [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range len, A * Real.exp (-u * R) *
            (pv k).elim 0 (fun x => Real.exp (-u * dist i x) * S) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          cases pv k with
          | none => simp
          | some x => exact mul_le_mul_of_nonneg_left (hS1 x) (Real.exp_pos _).le
      _ = A * Real.exp (-u * R) *
            ∑ k ∈ Finset.range len, (pv k).elim 0 (fun x => Real.exp (-u * dist i x) * S) := by
          rw [Finset.mul_sum]
      _ ≤ A * Real.exp (-u * R) * ∑ x, Real.exp (-u * dist i x) * S :=
          mul_le_mul_of_nonneg_left (pivot_sum len pv hinj _ fun x => by positivity) (by positivity)
      _ ≤ X := by
          rw [← Finset.sum_mul]
          have := mul_le_mul_of_nonneg_right (hS2 i) hS0
          calc A * Real.exp (-u * R) * ((∑ x, Real.exp (-u * dist i x)) * S)
              ≤ A * Real.exp (-u * R) * (S * S) := mul_le_mul_of_nonneg_left this (by positivity)
            _ = X := by ring
  have hcol : ∀ j, (∑ i, ‖E i j‖) ≤ X := by
    intro j
    calc (∑ i, ‖E i j‖) ≤ ∑ i, ∑ k ∈ Finset.range len, g i j k := Finset.sum_le_sum fun i _ => hentry i j
      _ = ∑ k ∈ Finset.range len, A * Real.exp (-u * R) *
            (pv k).elim 0 (fun x => Real.exp (-u * dist j x) * ∑ i, Real.exp (-u * dist i x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [g]; cases pv k <;> simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm]
      _ ≤ ∑ k ∈ Finset.range len, A * Real.exp (-u * R) *
            (pv k).elim 0 (fun x => Real.exp (-u * dist j x) * S) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          cases pv k with
          | none => simp
          | some x => exact mul_le_mul_of_nonneg_left (hS1 x) (Real.exp_pos _).le
      _ = A * Real.exp (-u * R) *
            ∑ k ∈ Finset.range len, (pv k).elim 0 (fun x => Real.exp (-u * dist j x) * S) := by
          rw [Finset.mul_sum]
      _ ≤ A * Real.exp (-u * R) * ∑ x, Real.exp (-u * dist j x) * S :=
          mul_le_mul_of_nonneg_left (pivot_sum len pv hinj _ fun x => by positivity) (by positivity)
      _ ≤ X := by
          rw [← Finset.sum_mul]
          have := mul_le_mul_of_nonneg_right (hS2 j) hS0
          calc A * Real.exp (-u * R) * ((∑ x, Real.exp (-u * dist j x)) * S)
              ≤ A * Real.exp (-u * R) * (S * S) := mul_le_mul_of_nonneg_left this (by positivity)
            _ = X := by ring
  have h := norm_le_schur_test E X X hX hX hrow hcol
  rwa [Real.sqrt_mul_self hX] at h

/-! ### Smallness of the far tails -/

/-- The far-tail size `t^{-C₀} e^{-(c/2) t^{-3}} (C₁ (c t³/2)^{-d})²` is at most `t` for small `t`. -/
theorem tail_small (C₀ C₁ c : ℝ) (d : ℕ) (hc : 0 < c) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      power t (-C₀) * Real.exp (-(c * t ^ 3 / 2) * power t (-6)) *
        (C₁ * power (c * t ^ 3 / 2) (-(d : ℝ))) ^ 2 ≤ t := by
  set a := c / 2 with ha
  have ha0 : 0 < a := by positivity
  set K := C₁ ^ 2 * (power a (-(d : ℝ))) ^ 2 with hK
  set q := C₀ + 6 * d + 1 with hq
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q a ha0
  have hev : ∀ᶠ z in Filter.atTop, K * (z ^ q * Real.exp (-a * z)) ≤ 1 := by
    have h2 := hlim.const_mul K
    rw [mul_zero] at h2
    exact h2.eventually (ge_mem_nhds one_pos)
  obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.1 hev
  refine ⟨1 / max Z 1, by positivity, fun t ht htt => ?_⟩
  have hM : 0 < max Z 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set z := 1 / t with hzdef
  have hz : max Z 1 < z := by
    rw [hzdef, lt_div_iff₀ ht]; rw [lt_div_iff₀ hM] at htt; linarith
  have hz1 : 1 ≤ z := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hz)
  have hzZ : Z ≤ z := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hz)
  have hz0 : 0 < z := by positivity
  have htz : t = z⁻¹ := by rw [hzdef, one_div, inv_inv]
  -- rewrite everything in z
  have e1 : power t (-C₀) = z ^ C₀ := by
    show t ^ (-C₀) = _
    rw [htz, Real.inv_rpow hz0.le, Real.rpow_neg hz0.le, inv_inv]
  have e2 : power t (-6) = z ^ 3 * z ^ 3 := by
    show t ^ (-6 : ℝ) = _
    rw [htz, Real.inv_rpow hz0.le, Real.rpow_neg hz0.le, inv_inv,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have e3 : power (c * t ^ 3 / 2) (-(d : ℝ)) = power a (-(d : ℝ)) * z ^ (3 * (d : ℝ)) := by
    show (c * t ^ 3 / 2) ^ (-(d : ℝ)) = a ^ (-(d : ℝ)) * _
    rw [show c * t ^ 3 / 2 = a * t ^ 3 by rw [ha]; ring, Real.mul_rpow ha0.le (by positivity)]
    congr 1
    rw [htz, inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.rpow_natCast z 3, ← Real.rpow_mul hz0.le]
    norm_num
  have e4 : -(c * t ^ 3 / 2) * (z ^ 3 * z ^ 3) = -(a * z ^ 3) := by
    have : t * z = 1 := by rw [htz, inv_mul_cancel₀ hz0.ne']
    have h3 : t ^ 3 * z ^ 3 = 1 := by rw [← mul_pow, this, one_pow]
    rw [ha]; linear_combination (-(c / 2) * z ^ 3) * h3
  rw [e1, e2, e3, e4]
  have hexp : Real.exp (-(a * z ^ 3)) ≤ Real.exp (-a * z) := by
    apply Real.exp_le_exp.2
    have : z ≤ z ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hz0.le (sub_nonneg.2 hz1)) (by linarith : (0 : ℝ) ≤ z + 1)]
    nlinarith
  have hkey := hZ z hzZ
  have hpow : z ^ C₀ * (z ^ (3 * (d : ℝ))) ^ 2 * z = z ^ q := by
    have h1 : (z ^ (3 * (d : ℝ))) ^ 2 = z ^ (6 * (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num; ring_nf
    rw [h1]
    calc z ^ C₀ * z ^ (6 * (d : ℝ)) * z = z ^ C₀ * z ^ (6 * (d : ℝ)) * z ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = z ^ q := by rw [← Real.rpow_add hz0, ← Real.rpow_add hz0]
  have hgoal : z ^ C₀ * Real.exp (-(a * z ^ 3)) *
      (C₁ * (power a (-(d : ℝ)) * z ^ (3 * (d : ℝ)))) ^ 2 * z ≤ 1 := by
    calc z ^ C₀ * Real.exp (-(a * z ^ 3)) *
          (C₁ * (power a (-(d : ℝ)) * z ^ (3 * (d : ℝ)))) ^ 2 * z
        = K * ((z ^ C₀ * (z ^ (3 * (d : ℝ))) ^ 2 * z) * Real.exp (-(a * z ^ 3))) := by
          rw [hK]; ring
      _ ≤ K * (z ^ q * Real.exp (-a * z)) := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hz0.le _)) (by positivity)
      _ ≤ 1 := hkey
  rw [htz]
  have hz' : 0 < z⁻¹ := inv_pos.2 hz0
  calc z ^ C₀ * Real.exp (-(a * z ^ 3)) * (C₁ * (power a (-(d : ℝ)) * z ^ (3 * (d : ℝ)))) ^ 2
      = (z ^ C₀ * Real.exp (-(a * z ^ 3)) *
          (C₁ * (power a (-(d : ℝ)) * z ^ (3 * (d : ℝ)))) ^ 2 * z) * z⁻¹ := by
        rw [mul_assoc _ z, mul_inv_cancel₀ hz0.ne', mul_one]
    _ ≤ 1 * z⁻¹ := mul_le_mul_of_nonneg_right hgoal hz'.le
    _ = z⁻¹ := one_mul _

/-! ### Sequence bookkeeping -/

theorem step_none {q : Sequence P} {t : ℝ} {r : P → ℂ} (hwf : q.wellFormed t r) {k : ℕ}
    (hk : k < q.length) (hpv : q.pivot k = none) :
    q.stepJ t r k = 0 ∧ q.stepLag t r k = 0 ∧ ∀ cols, q.stepRow t r cols k = 0 := by
  have h := hwf.2 k hk
  rw [hpv] at h
  simp only at h
  refine ⟨by simp [Sequence.stepJ, hpv], ?_, fun cols => ?_⟩
  · funext i; simp [Sequence.stepLag, h]
  · funext i; simp [Sequence.stepRow, h]

theorem le_power_of_le_one {t e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (he : e ≤ 1) :
    t ≤ power t e := by
  show t ≤ t ^ e
  calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
    _ ≤ t ^ e := Real.rpow_le_rpow_of_exponent_ge ht ht1 he

theorem power_split {t a b : ℝ} (ht : 0 < t) : power t (a + b) = power t a * power t b :=
  Real.rpow_add ht a b


end AndersonAC.AgentS45.NoReserve
