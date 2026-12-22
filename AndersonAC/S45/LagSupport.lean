module

-- Adapted from LagSupport by Yao Xu (Apache 2.0), with the estimates separated.
public import AndersonAC.S45.LagParts.Array

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
set_option maxHeartbeats 5000000
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

namespace AndersonAC.AgentS45.LagSupport

open AndersonAC.S45

lemma lag_exact_recurrence {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (x : P) (z : P → ℝ)
    (ht : 0 < t) (hsym : s.g.IsSymm) (hA : IsUnit (1 - s.K t))
    (ha : 1 - s.K t x x ≠ 0)
    (hden : 1 + ((z x : ℂ) + t * s.r x) * s.g x x ≠ 0)
    (hnew : IsUnit (1 - (AndersonAC.S45.deleteState t s x (z x)).K t)) :
    ∀ i (hi : i ∈ AndersonAC.S45.survivors x),
    AndersonAC.S45.lagInc t s x (z x) i =
        (AndersonAC.S45.restrict (1 - s.K t)⁻¹ (AndersonAC.S45.survivors x) *ᵥ
          ((fun j => lagRawForcingScaled t s z j.val x) +
            AndersonAC.S45.restrict (AndersonAC.S45.Jinc t s x (z x))
              (AndersonAC.S45.survivors x) *ᵥ
              (fun k => AndersonAC.S45.lagInc t s x (z x) k.val))) ⟨i, hi⟩ := by
  classical
  let S := AndersonAC.S45.survivors x
  let oldA : AndersonAC.S45.CMat P := 1 - s.K t
  let B : Matrix S S ℂ := AndersonAC.S45.scalarSchur oldA x
  let J : Matrix S S ℂ := AndersonAC.S45.restrict
    (AndersonAC.S45.Jinc t s x (z x)) S
  let M : Matrix S S ℂ := AndersonAC.S45.restrict oldA⁻¹ S
  let Anew : Matrix S S ℂ := 1 - (AndersonAC.S45.deleteState t s x (z x)).K t
  let root : ℂ := Real.sqrt t
  let inc : S → ℂ := fun j => AndersonAC.S45.lagInc t s x (z x) j.val
  let scaledForce : S → ℂ := fun j => lagRawForcingScaled t s z j.val x
  let force : S → ℂ := fun j => AndersonAC.S45.forcing t s x (z x) j.val
  let u : S → ℂ := fun j => root * inc j
  have hroot : root ≠ 0 := by
    dsimp [root]
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 ht))
  have hnewdet : IsUnit Anew.det := by
    apply (Matrix.isUnit_iff_isUnit_det Anew).mp
    simpa [Anew] using hnew
  have hexact (j : S) : u j = (Anew⁻¹ *ᵥ force) j := by
    have h := AndersonAC.AgentS45.lag_exact_proof t s x (z x) ht hsym hA ha hden hnew j.val j.property
    simpa [u, inc, force, Anew, root, AndersonAC.S45.State.P] using h
  have hu : u = Anew⁻¹ *ᵥ force := funext hexact
  have hsys : Anew *ᵥ u = force := by
    calc
      Anew *ᵥ u = Anew *ᵥ (Anew⁻¹ *ᵥ force) := by rw [hu]
      _ = (Anew * Anew⁻¹) *ᵥ force := by rw [← Matrix.mulVec_mulVec]
      _ = force := by rw [Matrix.mul_nonsing_inv Anew hnewdet]; simp
  have hupdate : Anew = B - J := by
    dsimp [Anew, B, J, oldA, S]
    exact lag_delete_A_update t s x (z x) ht ha hden
  have haA : oldA x x ≠ 0 := by
    simpa [oldA, Matrix.one_apply] using ha
  have hMB := lag_restrict_scalarSchur_left_inv oldA x hA haA
  have hMBu : M *ᵥ (B *ᵥ u) = u := by
    funext j
    simpa [M, B, oldA, S] using hMB u j
  have hsys' : (B - J) *ᵥ u = force := by rw [← hupdate]; exact hsys
  have hsysM : M *ᵥ (B *ᵥ u) - M *ᵥ (J *ᵥ u) = M *ᵥ force := by
    calc
      M *ᵥ (B *ᵥ u) - M *ᵥ (J *ᵥ u) = M *ᵥ (B *ᵥ u - J *ᵥ u) := by
        rw [Matrix.mulVec_sub]
      _ = M *ᵥ ((B - J) *ᵥ u) := by rw [Matrix.sub_mulVec]
      _ = M *ᵥ force := by rw [← hsys']
  have hforce (j : S) : force j = root * scaledForce j := by
    have hjx : j.val ≠ x := by simpa [S, AndersonAC.S45.survivors] using j.property
    have hU := lag_state_U_apply s t
    have hJscale :
        (AndersonAC.S45.Jinc t s x (z x) *ᵥ s.U t) j.val =
          Real.sqrt t * (AndersonAC.S45.Jinc t s x (z x) *ᵥ
            (fun k => s.lag t k)) j.val := by
      calc
        _ = (AndersonAC.S45.Jinc t s x (z x) *ᵥ
            ((Real.sqrt t : ℂ) • s.lag t)) j.val := by rw [hU]
        _ = ((Real.sqrt t : ℂ) •
            (AndersonAC.S45.Jinc t s x (z x) *ᵥ s.lag t)) j.val := by
              rw [Matrix.mulVec_smul]
        _ = _ := rfl
    have hdirect :
        -(AndersonAC.S45.gamma t s x (z x) + s.z t x /
          (1 - s.K t x x)) * s.K t j.val x =
        (Real.sqrt t : ℂ) *
          (-((AndersonAC.S45.gamma t s x (z x) +
              s.z t x * (1 - s.K t x x)⁻¹) / (Real.sqrt t : ℂ)) *
            s.K t j.val x) := by
      rw [div_eq_mul_inv]
      field_simp [hroot, ha]
    change AndersonAC.S45.forcing t s x (z x) j.val =
      (Real.sqrt t : ℂ) * lagRawForcingScaled t s z j.val x
    rw [AndersonAC.S45.forcing]
    simp only [hjx, if_false]
    rw [lagRawForcingScaled, hJscale, hdirect]
    rw [lagDirectScaled]
    simp only [hjx, if_false]
    field_simp [hroot, ha]
  have hscaled : force = root • scaledForce := by
    funext j
    simpa [Pi.smul_apply, smul_eq_mul] using hforce j
  have hsysM' : u - M *ᵥ (J *ᵥ u) = M *ᵥ force := by
    simpa only [hMBu] using hsysM
  have hJu : J *ᵥ u = root • (J *ᵥ inc) := by
    have hu' : u = root • inc := by
      funext j
      simp [u, Pi.smul_apply, smul_eq_mul]
    rw [hu', Matrix.mulVec_smul]
  have hMf : M *ᵥ force = root • (M *ᵥ scaledForce) := by
    rw [hscaled, Matrix.mulVec_smul]
  intro i hi
  have hcoord := congrFun hsysM' ⟨i, hi⟩
  have hrootEq : root * inc ⟨i, hi⟩ - root * (M *ᵥ (J *ᵥ inc)) ⟨i, hi⟩ =
      root * (M *ᵥ scaledForce) ⟨i, hi⟩ := by
    rw [hJu, Matrix.mulVec_smul, hMf] at hcoord
    simpa [u, inc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hcoord
  have hcancel : inc ⟨i, hi⟩ - (M *ᵥ (J *ᵥ inc)) ⟨i, hi⟩ =
      (M *ᵥ scaledForce) ⟨i, hi⟩ := by
    have h := congrArg (fun a : ℂ => root⁻¹ * a) hrootEq
    simpa [mul_sub, mul_assoc, hroot] using h
  have hfinal : inc ⟨i, hi⟩ = (M *ᵥ (scaledForce + J *ᵥ inc)) ⟨i, hi⟩ := by
    calc
      inc ⟨i, hi⟩ = (M *ᵥ scaledForce) ⟨i, hi⟩ +
          (M *ᵥ (J *ᵥ inc)) ⟨i, hi⟩ := eq_add_of_sub_eq hcancel
      _ = (M *ᵥ (scaledForce + J *ᵥ inc)) ⟨i, hi⟩ := by
        rw [Matrix.mulVec_add]
        simp only [Pi.add_apply]
  simpa [inc, scaledForce, M, J, S, lagRawForcingScaled] using hfinal

lemma lag_pad_mulVec_apply {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (B : Matrix S S ℂ) (u : P → ℂ) (i : S) :
    (AndersonAC.S45.pad S B *ᵥ u) i.val = (B *ᵥ (fun j : S => u j.val)) i := by
  classical
  let f : P → ℂ := fun x => if hx : x ∈ S then B i ⟨x, hx⟩ * u x else 0
  have hsubset : (∑ x ∈ S, f x) = ∑ x : P, f x := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro x hx hxnot
    simp [f, hxnot]
  have hattach : (∑ x ∈ S, f x) = ∑ x ∈ S.attach, f x :=
    (Finset.sum_attach (s := S) (f := f)).symm
  calc
    (AndersonAC.S45.pad S B *ᵥ u) i.val = ∑ x : P, f x := by
      simp [Matrix.mulVec, dotProduct, AndersonAC.S45.pad, f, i.property]
    _ = ∑ x ∈ S, f x := hsubset.symm
    _ = ∑ x ∈ S.attach, f x := hattach
    _ = (B *ᵥ (fun j : S => u j.val)) i := by simp [Matrix.mulVec, dotProduct, f]

lemma lag_exact_recurrence_full {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (t : ℝ) (s : AndersonAC.S45.State P) (z : P → ℝ)
    (ht : 0 < t) (hsym : s.g.IsSymm) (hA : IsUnit (1 - s.K t))
    (hlocal : ∀ x ∈ S,
      (1 - s.K t x x ≠ 0) ∧
      (1 + ((z x : ℂ) + t * s.r x) * s.g x x ≠ 0) ∧
      IsUnit (1 - (AndersonAC.S45.deleteState t s x (z x)).K t)) :
    ∀ x ∈ S, ∀ i,
      AndersonAC.S45.lagInc t s x (z x) i =
        Matrix.mulVec
          (AndersonAC.S45.pad (AndersonAC.S45.survivors x)
            (AndersonAC.S45.restrict (1 - s.K t)⁻¹
              (AndersonAC.S45.survivors x)))
          (fun j => lagRawForcingScaled t s z j x +
            Matrix.mulVec (AndersonAC.S45.Jinc t s x (z x))
              (fun k => AndersonAC.S45.lagInc t s x (z x) k) j) i := by
  classical
  intro x hxS i
  let T := AndersonAC.S45.survivors x
  let Mr := AndersonAC.S45.restrict (1 - s.K t)⁻¹ T
  let Jr := AndersonAC.S45.restrict (AndersonAC.S45.Jinc t s x (z x)) T
  let inc : T → ℂ := fun j => AndersonAC.S45.lagInc t s x (z x) j.val
  let fullY : P → ℂ := fun j => AndersonAC.S45.lagInc t s x (z x) j
  let fullInput : P → ℂ := fun j => lagRawForcingScaled t s z j x +
    (AndersonAC.S45.Jinc t s x (z x) *ᵥ fullY) j
  have hYsupport : ∀ j : P,
      (fun k => if hk : k ∈ T then inc ⟨k, hk⟩ else 0) j = fullY j := by
    intro j
    by_cases hj : j ∈ T
    · simp [fullY, inc, hj]
    · have hj' : j ∉ AndersonAC.S45.survivors x := by simpa [T] using hj
      have hzero : fullY j = 0 := by
        change AndersonAC.S45.lagInc t s x (z x) j = 0
        simp [AndersonAC.S45.lagInc, hj']
      simp [hj, hzero]
  have hYsupportFun :
      (fun k => if hk : k ∈ T then inc ⟨k, hk⟩ else 0) = fullY := funext hYsupport
  have hJrestrict : ∀ j : T,
      (Jr *ᵥ inc) j =
        (AndersonAC.S45.Jinc t s x (z x) *ᵥ fullY) j.val := by
    intro j
    rw [lag_restrict_mulVec_apply T (AndersonAC.S45.Jinc t s x (z x)) inc j]
    rw [hYsupportFun]
  have hrec := lag_exact_recurrence t s x z ht hsym hA
    (hlocal x hxS).1 (hlocal x hxS).2.1 (hlocal x hxS).2.2
  by_cases hi : i ∈ T
  · let u : T → ℂ := fun j => lagRawForcingScaled t s z j.val x + (Jr *ᵥ inc) j
    have hinput : u = fun j : T => fullInput j.val := by
      funext j
      simp [u, fullInput, lagRawForcingScaled, hJrestrict j]
    have h := hrec i hi
    change AndersonAC.S45.lagInc t s x (z x) i =
      (Mr *ᵥ (fun j : T => lagRawForcingScaled t s z j.val x + (Jr *ᵥ inc) j)) ⟨i, hi⟩ at h
    calc
      AndersonAC.S45.lagInc t s x (z x) i = (Mr *ᵥ u) ⟨i, hi⟩ := by
        simpa [u] using h
      _ = (AndersonAC.S45.pad T Mr *ᵥ fullInput) i := by
        calc
          _ = (Mr *ᵥ (fun j : T => fullInput j.val)) ⟨i, hi⟩ := by rw [hinput]
          _ = (AndersonAC.S45.pad T Mr *ᵥ fullInput) i :=
            (lag_pad_mulVec_apply T Mr fullInput ⟨i, hi⟩).symm
  · have hzero : AndersonAC.S45.lagInc t s x (z x) i = 0 := by
      have hi' : i ∉ AndersonAC.S45.survivors x := by simpa [T] using hi
      change (if h : i ∈ AndersonAC.S45.survivors x then _ else 0) = 0
      simp [hi']
    have hpad :
        (AndersonAC.S45.pad T Mr *ᵥ fullInput) i = 0 := by
      rw [Matrix.mulVec_apply_eq_sum]
      simp [AndersonAC.S45.pad, hi]
    rw [hzero, hpad]

lemma lag_prestate_basic_bounds {P : Type*} [Fintype P] [DecidableEq P]
    (C t : ℝ) (s : AndersonAC.S45.State P)
    (Λplus Wstar : AndersonAC.S45.Form P)
    (hC : 1 ≤ C) (ht : 0 < t)
    (hpre : AndersonAC.S45.Prestate t C Λplus Wstar s)
    (hsmall : C * AndersonAC.S45.power t AndersonAC.S45.beta ≤ 1 / 2) :
    ∀ i, ‖s.rawLag i‖ ≤
        2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2) ∧
      |s.q i - s.p i| ≤ 2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2) ∧
      (∑ j, ‖s.h t i j‖ ^ 2) ≤
        C * (C + 2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2)) ∧
      ‖s.h t i i‖ ≤ Real.sqrt t *
        (C + 2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2)) := by
  intro i
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hcp : 0 < 1 / C := by positivity
  have hsmall' : AndersonAC.S45.power t AndersonAC.S45.beta / (1 / C) ≤ 1 / 2 := by
    calc
      AndersonAC.S45.power t AndersonAC.S45.beta / (1 / C) =
          C * AndersonAC.S45.power t AndersonAC.S45.beta := by
            field_simp [ne_of_gt hCpos]
      _ ≤ 1 / 2 := hsmall
  have hraw := AgentS45.diag_from_lag s t (AndersonAC.S45.power t AndersonAC.S45.beta)
    (1 / C) C hpre.ward hpre.invertible hpre.lag_cap hcp
    (fun j => (hpre.broad j).2.1) (fun j => (hpre.broad j).1)
    (Real.rpow_nonneg ht.le _) hsmall' i
  have hraw' : ‖s.rawLag i‖ ≤
      2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2) := by
    simpa [pow_two] using hraw
  have hqd : s.q i - s.p i = (s.rawLag i).im := by
    simp [AndersonAC.S45.State.q, AndersonAC.S45.State.p,
      AndersonAC.S45.State.rawLag]
  have hqpRaw : |s.q i - s.p i| ≤ ‖s.rawLag i‖ := by
    rw [hqd]
    exact Complex.abs_im_le_norm _
  have hqp : |s.q i - s.p i| ≤
      2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2) := by
    exact hqpRaw.trans hraw'
  have hqle : s.q i ≤ C + ‖s.rawLag i‖ := by
    have := abs_le.mp hqpRaw
    linarith [(hpre.broad i).2.2]
  have hrowraw : (∑ j, ‖s.h t i j‖ ^ 2) ≤
      (C + ‖s.rawLag i‖) / (1 / C) := by
    apply (le_div_iff₀ hcp).2
    calc
      (∑ j, ‖s.h t i j‖ ^ 2) * (1 / C) =
          ∑ j, (1 / C) * ‖s.h t i j‖ ^ 2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, s.p j * ‖s.h t i j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hpre.broad j).2.1 (sq_nonneg _)
      _ = s.q i := by simpa [AndersonAC.S45.State.q] using
          AgentS45.ward_row hpre.ward i
      _ ≤ C + ‖s.rawLag i‖ := hqle
  have hrow : (∑ j, ‖s.h t i j‖ ^ 2) ≤
      C * (C + 2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2)) := by
    have hratio : (C + ‖s.rawLag i‖) / (1 / C) ≤
        C * (C + 2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2)) := by
      calc
        (C + ‖s.rawLag i‖) / (1 / C) = C * (C + ‖s.rawLag i‖) := by
          field_simp [ne_of_gt hCpos]
        _ ≤ C * (C + 2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith [hraw']) hCpos.le
    exact hrowraw.trans hratio
  have hgi : ‖s.g i i‖ ≤ C + ‖s.rawLag i‖ := by
    have heq : s.g i i = s.r i + s.rawLag i := by
      simp [AndersonAC.S45.State.rawLag]
    rw [heq]
    calc
      ‖s.r i + s.rawLag i‖ ≤ ‖s.r i‖ + ‖s.rawLag i‖ := norm_add_le _ _
      _ ≤ C + ‖s.rawLag i‖ := by linarith [(hpre.broad i).1]
  have hdiag : ‖s.h t i i‖ ≤ Real.sqrt t *
      (C + 2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2)) := by
    calc
      ‖s.h t i i‖ = Real.sqrt t * ‖s.g i i‖ := by
        simp [AndersonAC.S45.State.h, Pi.smul_apply, smul_eq_mul,
          norm_mul, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt t * (C + ‖s.rawLag i‖) :=
        mul_le_mul_of_nonneg_left hgi (Real.sqrt_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        linarith
  exact ⟨hraw', hqp, hrow, hdiag⟩

lemma lag_gamma_bounds_of_prestate {P : Type*} [Fintype P] [DecidableEq P]
    (C t : ℝ) (s : AndersonAC.S45.State P) (Λplus Wstar : AndersonAC.S45.Form P)
    (S : Finset P) (z : P → ℝ) (hC : 1 ≤ C) (ht : 0 < t) (htle : t ≤ 1)
    (hpre : AndersonAC.S45.Prestate t C Λplus Wstar s)
    (hsmall : C * AndersonAC.S45.power t AndersonAC.S45.beta ≤ 1 / 2)
    (hepssmall : Real.sqrt t < (4 * (2 * C + 2 * (1 + C ^ 2)) ^ 2)⁻¹)
    (hz : ∀ x ∈ S, |z x| ≤ C * Real.sqrt t) :
    ∀ x ∈ S,
      (1 + ((z x : ℂ) + t * s.r x) * s.g x x ≠ 0) ∧
      ‖AndersonAC.S45.gamma t s x (z x)‖ ≤ 4 * (2 * C + 2 * (1 + C ^ 2)) := by
  intro x hx
  have hb := lag_prestate_basic_bounds C t s Λplus Wstar hC ht hpre hsmall x
  have hβnonneg : 0 ≤ AndersonAC.S45.beta := by norm_num [AndersonAC.S45.beta,
    AndersonAC.S45.delta]
  have hpw : AndersonAC.S45.power t AndersonAC.S45.beta ≤ 1 := by
    exact Real.rpow_le_one ht.le htle hβnonneg
  have hrawsmall : ‖s.rawLag x‖ ≤ 2 * (1 + C ^ 2) := by
    calc
      ‖s.rawLag x‖ ≤ 2 * AndersonAC.S45.power t AndersonAC.S45.beta * (1 + C ^ 2) := hb.1
      _ ≤ 2 * (1 + C ^ 2) := by nlinarith [hpw, sq_nonneg C]
  have hstate : ‖s.g x x‖ + ‖s.r x‖ ≤ 2 * C + 2 * (1 + C ^ 2) := by
    have hgeq : s.g x x = s.r x + s.rawLag x := by
      simp [AndersonAC.S45.State.rawLag]
    have hg : ‖s.g x x‖ ≤ C + ‖s.rawLag x‖ := by
      rw [hgeq]
      calc
        ‖s.r x + s.rawLag x‖ ≤ ‖s.r x‖ + ‖s.rawLag x‖ := norm_add_le _ _
        _ ≤ C + ‖s.rawLag x‖ := by linarith [(hpre.broad x).1]
    have hr := (hpre.broad x).1
    linarith
  have hCstate : 1 ≤ 2 * C + 2 * (1 + C ^ 2) := by nlinarith [hC]
  let eps : ℝ := Real.sqrt t
  let eta : ℝ := z x / Real.sqrt t
  have hepspos : 0 < eps := by simp [eps, ht]
  have hepsle : eps ≤ 1 := by simpa [eps] using (Real.sqrt_le_one.mpr htle)
  have hepssq : eps ^ 2 = t := by simp [eps, Real.sq_sqrt ht.le]
  have heta : eps * eta = z x := by
    dsimp [eps, eta]
    field_simp [ne_of_gt (Real.sqrt_pos.2 ht)]
  have hetaBound : |eta| ≤ C := by
    dsimp [eta]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 ht)]
    exact (div_le_iff₀ (Real.sqrt_pos.2 ht)).2 (hz x hx)
  have hetaBound' : |eta| ≤ 2 * C + 2 * (1 + C ^ 2) := by
    exact hetaBound.trans (by nlinarith [hC, sq_nonneg C])
  have hg := AgentS45.gamma_pointwise_bounds
    (2 * C + 2 * (1 + C ^ 2)) t eps eta (z x) s x hCstate ht
    hepspos hepsle hepssmall hepssq heta hetaBound' hstate
  exact ⟨hg.1, hg.2.1⟩

lemma lag_restrict_row_sum_le {P : Type*} [Fintype P] [DecidableEq P]
    (A : AndersonAC.S45.CMat P) (S : Finset P) (i : S) :
    (∑ j : S, ‖AndersonAC.S45.restrict A S i j‖) ≤
      AndersonAC.S45.rowNorm A := by
  have hattach :
      (∑ j : S, ‖A i.val j.val‖) = ∑ j ∈ S, ‖A i.val j‖ := by
    simpa using (Finset.sum_attach (s := S) (f := fun j => ‖A i.val j‖))
  calc
    (∑ j : S, ‖AndersonAC.S45.restrict A S i j‖) =
        ∑ j : S, ‖A i.val j.val‖ := by rfl
    _ = ∑ j ∈ S, ‖A i.val j‖ := hattach
    _ ≤ ∑ j, ‖A i.val j‖ :=
      sum_subset_univ_le S (fun j => ‖A i.val j‖) (fun _ => norm_nonneg _)
    _ ≤ AndersonAC.S45.rowNorm A := rowSum_le_rowNorm A i.val

lemma lag_poststate_caps_of_prestate {P : Type*} [Fintype P] [DecidableEq P]
    (C t : ℝ) (s : AndersonAC.S45.State P) (Λplus Wstar : AndersonAC.S45.Form P)
    (S : Finset P) (z : P → ℝ) (R M G L : ℝ)
    (hC : 1 ≤ C) (ht : 0 < t) (hpre : AndersonAC.S45.Prestate t C Λplus Wstar s)
    (hrow : ∀ i, ∑ j, ‖s.h t i j‖ ^ 2 ≤ R) (hR : 0 ≤ R)
    (hmax : ∀ i j, ‖s.h t i j‖ ≤ M) (hM : 0 ≤ M)
    (hgamma : ∀ x ∈ S, ‖AndersonAC.S45.gamma t s x (z x)‖ ≤ G)
    (hden : ∀ x ∈ S, 1 + ((z x : ℂ) + t * s.r x) * s.g x x ≠ 0)
    (hG : 0 ≤ G) (hProw : AndersonAC.S45.rowNorm (s.P t) ≤ L) (hL : 0 ≤ L)
    (hsmall : L * (2 * G * M * R + (G ^ 2 + 2) * M ^ 2 * R) < 1) :
    ∀ x ∈ S,
      (1 - s.K t x x ≠ 0) ∧
      (‖(1 - s.K t x x)⁻¹‖ ≤ 2) ∧
      IsUnit (1 - (AndersonAC.S45.deleteState t s x (z x)).K t) := by
  intro x hxS
  have hKxx : ‖s.K t x x‖ ≤ 1 / 2 := by
    exact (lag_matrix_entry_norm_le (s.K t) x x).trans hpre.K_cap
  have ha : 1 - s.K t x x ≠ 0 := by
    intro heq
    have hKone : s.K t x x = 1 := by
      calc
        s.K t x x = 1 - (1 - s.K t x x) := by ring
        _ = 1 := by rw [heq]; ring
    have hnorm : ‖s.K t x x‖ = 1 := by
      simpa using congrArg norm hKone
    linarith
  have hdenNorm : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) - s.K t x x‖ := by
    have htriangle : (1 : ℝ) ≤ ‖(1 : ℂ) - s.K t x x‖ + ‖s.K t x x‖ := by
      calc
        1 = ‖(1 : ℂ)‖ := by norm_num
        _ = ‖((1 : ℂ) - s.K t x x) + s.K t x x‖ := by congr 1 <;> ring
        _ ≤ ‖(1 : ℂ) - s.K t x x‖ + ‖s.K t x x‖ := norm_add_le _ _
    linarith
  have hinv : ‖(1 - s.K t x x)⁻¹‖ ≤ 2 := by
    have hpos : 0 < ‖(1 : ℂ) - s.K t x x‖ := lt_of_lt_of_le (by norm_num) hdenNorm
    rw [norm_inv]
    rw [← one_div]
    apply (div_le_iff₀ hpos).2
    nlinarith
  let T := AndersonAC.S45.survivors x
  let oldA : AndersonAC.S45.CMat P := 1 - s.K t
  let Jfull := AndersonAC.S45.Jinc t s x (z x)
  let Jr := AndersonAC.S45.restrict Jfull T
  let Mr := AndersonAC.S45.restrict oldA⁻¹ T
  let B := AndersonAC.S45.scalarSchur oldA x
  have hJrows : ∀ i : T,
      ∑ j : T, ‖Jr i j‖ ≤ 2 * G * M * R + (G ^ 2 + 2) * M ^ 2 * R := by
    have hJ := lagJinc_rowSum_bound t s x (z x) R M G 2 hR hM hG (by norm_num)
      hrow hmax (hgamma x hxS) hinv
    intro i
    have hattach : (∑ j : T, ‖Jr i j‖) =
        ∑ j ∈ T, ‖Jfull i.val j‖ := by
      simpa [Jr, AndersonAC.S45.restrict, Jfull] using
        (Finset.sum_attach (s := T) (f := fun j => ‖Jfull i.val j‖))
    rw [hattach]
    simpa [T] using hJ i.val
  have hMrows : ∀ i : T, ∑ j : T, ‖Mr i j‖ ≤ L := by
    intro i
    exact (lag_restrict_row_sum_le oldA⁻¹ T i).trans (by
      simpa [oldA, AndersonAC.S45.State.P] using hProw)
  have hupdate :
      (1 - (AndersonAC.S45.deleteState t s x (z x)).K t) = B - Jr := by
    dsimp [B, Jr, Jfull, Mr, oldA, T]
    exact lag_delete_A_update t s x (z x) ht ha (hden x hxS)
  have haA : oldA x x ≠ 0 := by simpa [oldA, Matrix.one_apply] using ha
  have hMB := lag_restrict_scalarSchur_left_inv oldA x hpre.invertible haA
  have hMB' : ∀ v : T → ℂ, ∀ i : T, (Mr *ᵥ (B *ᵥ v)) i = v i := by
    intro v i
    simpa [Mr, B, oldA, T] using hMB v i
  have hnew := lag_unit_small_perturbation B Jr Mr
    (1 - (AndersonAC.S45.deleteState t s x (z x)).K t) L
    (2 * G * M * R + (G ^ 2 + 2) * M ^ 2 * R)
    hL (by positivity) hsmall hupdate hMB' hMrows hJrows
  exact ⟨ha, hinv, hnew⟩

lemma lag_logFactor_mul_power_bound {e t : ℝ} (he : 0 < e)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    logFactor t * power t e ≤ 1 + 1 / e := by
  have hy : 0 < power t e := Real.rpow_pos_of_pos ht _
  have hy1 : power t e ≤ 1 := Real.rpow_le_one ht.le ht1 he.le
  have hlog : Real.log (1 / t) ≤ (1 / t) ^ e / e :=
    Real.log_le_rpow_div (by positivity) he
  have hrecip : (1 / t) ^ e = (power t e)⁻¹ := by
    rw [one_div]
    exact Real.inv_rpow ht.le e
  have hinv : (1 / t) ^ e * power t e = 1 := by
    rw [hrecip]
    exact inv_mul_cancel₀ (ne_of_gt hy)
  unfold logFactor
  calc
    (1 + Real.log (1 / t)) * power t e ≤
        (1 + (1 / t) ^ e / e) * power t e :=
      mul_le_mul_of_nonneg_right (by linarith) hy.le
    _ = power t e + 1 / e := by
      calc
        (1 + (1 / t) ^ e / e) * power t e =
            power t e + ((1 / t) ^ e * power t e) / e := by ring
        _ = power t e + 1 / e := by rw [hinv]
    _ ≤ 1 + 1 / e := by linarith

lemma lag_logFactor_sq_power_small {e a : ℝ} (he : 0 < e) (ha : 0 < a) :
    ∃ t0 > 0, ∀ t, 0 < t → t < t0 → logFactor t ^ 2 * power t e < a := by
  let f : ℝ := e / 4
  let M : ℝ := 1 + 1 / f
  have hf : 0 < f := by dsimp [f]; linarith
  have hM : 0 < M := by dsimp [M]; positivity
  have hsmallExp : 0 < e / 2 := by linarith
  have hsmallVal : 0 < a / M ^ 2 := by positivity
  obtain ⟨t1, ht1, hpowerSmall⟩ := power_small hsmallExp hsmallVal
  let t0 := min t1 1
  refine ⟨t0, lt_min ht1 zero_lt_one, ?_⟩
  intro t ht htt
  have htt1 : t ≤ 1 := (lt_of_lt_of_le htt (min_le_right _ _)).le
  have httt1 : t < t1 := lt_of_lt_of_le htt (min_le_left _ _)
  have hlog := lag_logFactor_mul_power_bound hf ht htt1
  have hpower := hpowerSmall t ht httt1
  have hbase : 0 ≤ logFactor t * power t f := by
    unfold logFactor
    have harg : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    have hlog0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg harg
    exact mul_nonneg (by linarith) (le_of_lt (Real.rpow_pos_of_pos ht f))
  have hM0 : 0 ≤ M := hM.le
  have hbaseSq : (logFactor t * power t f) ^ 2 ≤ M ^ 2 :=
    (sq_le_sq₀ hbase hM0).2 hlog
  have hpowEq : (power t f) ^ 2 = power t (e / 2) := by
    change Real.rpow t (e / 4) ^ 2 = Real.rpow t (e / 2)
    calc
      Real.rpow t (e / 4) ^ 2 = Real.rpow t ((e / 4) * 2) :=
        (Real.rpow_mul_natCast ht.le (e / 4) 2).symm
      _ = Real.rpow t (e / 2) := by congr 1 <;> ring
  have hsplit : power t e = power t (e / 2) * power t (e / 2) := by
    change Real.rpow t e = Real.rpow t (e / 2) * Real.rpow t (e / 2)
    calc
      Real.rpow t e = Real.rpow t (e / 2 + e / 2) := by congr 1 <;> ring
      _ = Real.rpow t (e / 2) * Real.rpow t (e / 2) := Real.rpow_add ht _ _
  have heq : logFactor t ^ 2 * power t e =
      (logFactor t * power t f) ^ 2 * power t (e / 2) := by
    rw [hsplit, mul_pow, hpowEq]
    ring
  calc
    logFactor t ^ 2 * power t e =
        (logFactor t * power t f) ^ 2 * power t (e / 2) := heq
    _ ≤ M ^ 2 * power t (e / 2) :=
      mul_le_mul_of_nonneg_right hbaseSq (Real.rpow_nonneg ht.le _)
    _ < M ^ 2 * (a / M ^ 2) :=
      mul_lt_mul_of_pos_left hpower (by positivity)
    _ = a := by field_simp [ne_of_gt hM]

lemma lag_power_sq_eq {t e : ℝ} (ht : 0 < t) :
    power t e ^ 2 = power t (2 * e) := by
  change Real.rpow t e ^ 2 = Real.rpow t (2 * e)
  calc
    Real.rpow t e ^ 2 = Real.rpow t (e * 2) :=
      (Real.rpow_mul_natCast ht.le e 2).symm
    _ = Real.rpow t (2 * e) := by congr 1 <;> ring

lemma lag_power_mul_eq {t a b : ℝ} (ht : 0 < t) :
    power t a * power t b = power t (a + b) := by
  change Real.rpow t a * Real.rpow t b = Real.rpow t (a + b)
  exact (Real.rpow_add ht a b).symm

def lagGammaBound (C : ℝ) : ℝ := 4 * (2 * C + 2 * (1 + C ^ 2))

def lagPerturbBound (C A : ℝ) : ℝ :=
  A * (2 * lagGammaBound C + (lagGammaBound C ^ 2 + 2))

def lagContractionBound (C A : ℝ) : ℝ :=
  2 * (2 * lagGammaBound C) ^ 2 * A ^ 2 +
    2 * (lagGammaBound C ^ 2 + 2) ^ 2 * A ^ 2

def lagForcingBound (C A : ℝ) : ℝ :=
  2 * (lagGammaBound C + 2 * A) ^ 2 +
    16 * (2 * lagGammaBound C) ^ 2 * A ^ 2 +
    4 * (lagGammaBound C ^ 2 + 2) ^ 2 * A ^ 2

lemma lag_pivot_inverse_bound {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (hK : ‖s.K t‖ ≤ 1 / 2) :
    ∀ x, 1 - s.K t x x ≠ 0 ∧ ‖(1 - s.K t x x)⁻¹‖ ≤ 2 := by
  intro x
  have hKxx : ‖s.K t x x‖ ≤ 1 / 2 :=
    (lag_matrix_entry_norm_le (s.K t) x x).trans hK
  have hnonzero : 1 - s.K t x x ≠ 0 := by
    intro heq
    have hEq : s.K t x x = 1 := by
      calc
        s.K t x x = 1 - (1 - s.K t x x) := by ring
        _ = 1 := by rw [heq]; ring
    have hnorm : ‖s.K t x x‖ = 1 := by simpa [hEq]
    linarith
  have hden : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) - s.K t x x‖ := by
    have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - s.K t x x‖ + ‖s.K t x x‖ := by
      calc
        1 = ‖(1 : ℂ)‖ := by norm_num
        _ = ‖((1 : ℂ) - s.K t x x) + s.K t x x‖ := by congr 1 <;> ring
        _ ≤ ‖(1 : ℂ) - s.K t x x‖ + ‖s.K t x x‖ := norm_add_le _ _
    linarith
  have hinv : ‖(1 - s.K t x x)⁻¹‖ ≤ 2 := by
    rw [norm_inv, ← one_div]
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)).2
    nlinarith
  exact ⟨hnonzero, hinv⟩


end AndersonAC.AgentS45.LagSupport
