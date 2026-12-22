module

public import AndersonAC.S45.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The pivot inequalities require only four of the numerical hypotheses
besides Ward. Adapted from Yao Xu, S45/PrestateProof.lean, Apache 2.0.
The support can be any subtype of the current active set. -/
noncomputable section
namespace AndersonAC.S45.Initial
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators

structure Safe {ι : Type} [Fintype ι] [DecidableEq ι]
    (t C : ℝ) (s : State ι) : Prop where
  scale : 0 < t ∧ t < 1
  broad : ∀ i, ‖s.r i‖ ≤ C ∧ 1 / C ≤ s.p i ∧ s.p i ≤ C
  ward : s.ward t
  invertible : IsUnit (1 - s.K t)
  lag_cap : ∀ i, ‖s.lag t i‖ ≤ power t beta

private theorem ward_row_sum {ι : Type} [Fintype ι] [DecidableEq ι] (t C : ℝ) 
    (s : State ι) (hs : Safe t C s) (i : ι) :
    (∑ j, s.F t i j * s.p j) = s.q i := by
  have hw := hs.ward
  change s.h t * diagonal (fun j => (s.p j : ℂ)) * (s.h t)ᴴ = matrixIm s.g at hw
  have hi := congrFun (congrFun hw i) i
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply] at hi
  have hsum : (∑ j, ((s.h t i j).re * ((s.h t i j).re * s.p j) +
      (s.h t i j).im * ((s.h t i j).im * s.p j))) =
      ∑ j, ((s.h t i j).re ^ 2 + (s.h t i j).im ^ 2) * s.p j := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  calc
    (∑ j, ‖s.h t i j‖ ^ 2 * s.p j) =
        ∑ j, ((s.h t i j).re ^ 2 + (s.h t i j).im ^ 2) * s.p j := by
      simp only [Complex.sq_norm, Complex.normSq_apply]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (s.g i i).im := by
      rw [← hsum]
      simpa [matrixIm, State.q, State.F, entryAbsSquare, Complex.mul_conj',
        Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using congrArg Complex.re hi

private theorem rawLag_eq_one_sub_K_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (t C : ℝ) 
    (s : State ι) (hs : Safe t C s) :
    s.rawLag = (1 - s.K t) *ᵥ s.lag t := by
  change s.rawLag = (1 - s.K t) *ᵥ ((1 - s.K t)⁻¹ *ᵥ s.rawLag)
  have hmv : (1 - s.K t) *ᵥ ((1 - s.K t)⁻¹ *ᵥ s.rawLag) =
      ((1 - s.K t) * (1 - s.K t)⁻¹) *ᵥ s.rawLag := by
    exact Matrix.mulVec_mulVec s.rawLag (1 - s.K t) ((1 - s.K t)⁻¹)
  letI : Invertible (1 - s.K t) := hs.invertible.invertible
  have hcancel : (1 - s.K t) * (1 - s.K t)⁻¹ = 1 :=
    Matrix.mul_inv_of_invertible (A := 1 - s.K t)
  rw [hmv, hcancel]
  simp

private theorem rawLag_pointwise_le {ι : Type} [Fintype ι] [DecidableEq ι] (t C : ℝ) 
    (s : State ι) (hs : Safe t C s) (i : ι) :
    ‖s.rawLag i‖ ≤ power t beta * (1 + ∑ j, s.F t i j) := by
  rw [rawLag_eq_one_sub_K_mulVec t C s hs]
  have hi : ((1 - s.K t) *ᵥ s.lag t) i =
      s.lag t i - ∑ j, s.K t i j * s.lag t j := by
    rw [sub_mulVec, one_mulVec]
    simp [Matrix.mulVec, dotProduct]
  rw [hi]
  calc
    ‖s.lag t i - ∑ j, s.K t i j * s.lag t j‖ ≤
        ‖s.lag t i‖ + ‖∑ j, s.K t i j * s.lag t j‖ := norm_sub_le _ _
    _ ≤ ‖s.lag t i‖ + ∑ j, ‖s.K t i j * s.lag t j‖ :=
      add_le_add (le_rfl) (by
        exact norm_sum_le (Finset.univ : Finset ι)
          (fun j => s.K t i j * s.lag t j))
    _ ≤ power t beta * (1 + ∑ j, s.F t i j) := by
      have hlag := hs.lag_cap
      have hF : ∀ j, ‖s.K t i j‖ = s.F t i j := by
        intro j
        simp [State.K, State.F, entryAbsSquare, AndersonAC.Blueprint.entrywiseSquare,
          norm_pow]
      have hFnonneg : ∀ j, 0 ≤ s.F t i j := fun j => by
        rw [← hF j]
        exact norm_nonneg _
      have hsum := Finset.sum_le_sum (fun j (_hj : j ∈ Finset.univ) => by
        calc
          ‖s.K t i j * s.lag t j‖ ≤ ‖s.K t i j‖ * ‖s.lag t j‖ := norm_mul_le _ _
          _ ≤ s.F t i j * power t beta :=
            mul_le_mul (hF j).le (hlag j) (norm_nonneg _) (hFnonneg j))
      calc
        ‖s.lag t i‖ + ∑ j, ‖s.K t i j * s.lag t j‖ ≤
            power t beta + ∑ j, s.F t i j * power t beta := by
          exact add_le_add (hlag i) hsum
        _ = power t beta * (1 + ∑ j, s.F t i j) := by
          simp_rw [mul_comm (s.F t i _) (power t beta)]
          rw [← Finset.mul_sum]
          ring

private theorem ward_row_bound {ι : Type} [Fintype ι] [DecidableEq ι] (t C : ℝ) 
    (s : State ι) (hs : Safe t C s) (hC : 1 ≤ C) (i : ι) :
    (∑ j, s.F t i j) ≤ C * s.q i := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hF0 : ∀ j, 0 ≤ s.F t i j := by
    intro j
    simp [State.F, entryAbsSquare]
  calc
    (∑ j, s.F t i j) ≤ ∑ j, C * (s.F t i j * s.p j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hp := (hs.broad j).2.1
      have hCp : 1 ≤ C * s.p j := by
        simpa [mul_comm] using (div_le_iff₀ hCpos).mp hp
      calc
        s.F t i j = s.F t i j * 1 := by ring
        _ ≤ s.F t i j * (C * s.p j) :=
          mul_le_mul_of_nonneg_left hCp (hF0 j)
        _ = C * (s.F t i j * s.p j) := by ring
    _ = C * (∑ j, s.F t i j * s.p j) := by
      rw [← Finset.mul_sum]
    _ = C * s.q i := by rw [ward_row_sum t C s hs i]

theorem exists_small_scale {C : ℝ} (hC : 1 ≤ C) :
    ∃ t0 > 0, t0 ≤ 1 ∧ ∀ t, 0 < t → t < t0 →
      C * power t beta ≤ 1 / 2 ∧ 10 * C ^ 4 * power t beta ≤ 1 / 2 := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hCpow2 : 1 ≤ C ^ 2 := by nlinarith [sq_nonneg (C - 1)]
  have hCpow3 : 1 ≤ C ^ 3 := by
    calc
      1 ≤ C ^ 2 := hCpow2
      _ = C ^ 2 * 1 := by ring
      _ ≤ C ^ 2 * C := mul_le_mul_of_nonneg_left hC (sq_nonneg C)
      _ = C ^ 3 := by ring
  have hCpow4 : 1 ≤ C ^ 4 := by
    calc
      1 ≤ C ^ 2 := hCpow2
      _ = 1 * C ^ 2 := by ring
      _ ≤ C ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_right hCpow2 (sq_nonneg C)
      _ = C ^ 4 := by ring
  have hβ : 0 < beta := by norm_num [beta, delta]
  have hβinv : 0 < 1 / beta := one_div_pos.mpr hβ
  let a : ℝ := 1 / (40 * C ^ 4)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha_le : a ≤ 1 := by
    dsimp [a]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hCpow4]
  have ht0pos : 0 < a ^ (1 / beta) := Real.rpow_pos_of_pos ha _
  have ht0le : a ^ (1 / beta) ≤ 1 :=
    Real.rpow_le_one ha.le ha_le (le_of_lt hβinv)
  refine ⟨a ^ (1 / beta), ht0pos, ht0le, ?_⟩
  intro t ht htlt
  have hpoweq : (a ^ (1 / beta)) ^ beta = a := by
    rw [← Real.rpow_mul ha.le]
    have hprod : (1 / beta) * beta = 1 := by field_simp [ne_of_gt hβ]
    rw [hprod, Real.rpow_one]
  have htpow : power t beta < a := by
    dsimp [power]
    calc
      t ^ beta < (a ^ (1 / beta)) ^ beta :=
        Real.rpow_lt_rpow (le_of_lt ht) htlt hβ
      _ = a := hpoweq
  have hmul : C * power t beta < C * a := mul_lt_mul_of_pos_left htpow hCpos
  have hCa : C * a = 1 / (40 * C ^ 3) := by dsimp [a]; field_simp
  have hC4a : 10 * C ^ 4 * a = 1 / 4 := by dsimp [a]; field_simp; ring
  have hfirst : C * power t beta ≤ 1 / 2 := by
    have hbound : 1 / (40 * C ^ 3) ≤ 1 / 40 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [hCpow3]
    rw [hCa] at hmul
    linarith
  have hsecond : 10 * C ^ 4 * power t beta ≤ 1 / 2 := by
    have hmul' : 10 * C ^ 4 * power t beta < 10 * C ^ 4 * a :=
      mul_lt_mul_of_pos_left htpow (by positivity)
    rw [hC4a] at hmul'
    linarith
  exact ⟨hfirst, hsecond⟩

theorem broad_prestate_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (t C : ℝ) 
    (s : State ι) (hs : Safe t C s) (hC : 1 ≤ C)
    (hsmall : C * power t beta ≤ 1 / 2) :
    ∀ i, ‖s.rawLag i‖ ≤ 10 * C ^ 3 * power t beta ∧
      |s.q i - s.p i| ≤ 10 * C ^ 3 * power t beta ∧
      (∑ j, s.F t i j) ≤ 10 * C ^ 3 ∧
      ‖s.h t i i‖ ≤ 10 * C ^ 3 * Real.sqrt t ∧ ‖s.g i i‖ ≤ 6*C^2 := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hpow0 : 0 ≤ power t beta := le_of_lt (Real.rpow_pos_of_pos hs.scale.1 beta)
  have hpowle : power t beta ≤ 1 := by
    dsimp [power]
    exact Real.rpow_le_one hs.scale.1.le hs.scale.2.le (by norm_num [beta, delta])
  intro i
  have hrow := ward_row_bound t C s hs hC i
  have hraw := rawLag_pointwise_le t C s hs i
  have hF0 : ∀ j, 0 ≤ s.F t i j := by
    intro j
    simp [State.F, entryAbsSquare]
  have hqp_eq : s.q i - s.p i = (s.rawLag i).im := by
    simp [State.q, State.p, State.rawLag, Complex.sub_im]
  have hqp : |s.q i - s.p i| ≤ ‖s.rawLag i‖ := by
    rw [hqp_eq]
    exact Complex.abs_im_le_norm _
  have hq_nonneg : 0 ≤ s.q i := by
    rw [← ward_row_sum t C s hs i]
    apply Finset.sum_nonneg
    intro j hj
    have hp := (hs.broad j).2.1
    have hp0 : 0 ≤ s.p j := le_trans (by positivity) hp
    exact mul_nonneg (hF0 j) hp0
  have hq_upper : s.q i ≤ 2 * (C + 1) := by
    have hpupper := (hs.broad i).2.2
    have habs : s.q i ≤ s.p i + |s.q i - s.p i| := by
      have h := le_abs_self (s.q i - s.p i)
      linarith
    have hqpupper : |s.q i - s.p i| ≤ power t beta * (1 + C * s.q i) := by
      calc
        |s.q i - s.p i| ≤ ‖s.rawLag i‖ := hqp
        _ ≤ power t beta * (1 + ∑ j, s.F t i j) := hraw
        _ ≤ power t beta * (1 + C * s.q i) :=
          mul_le_mul_of_nonneg_left (by linarith [hrow]) hpow0
    have hineq : s.q i ≤ C + power t beta * (1 + C * s.q i) := by
      calc
        s.q i ≤ s.p i + |s.q i - s.p i| := habs
        _ ≤ C + power t beta * (1 + C * s.q i) := by
          exact add_le_add hpupper hqpupper
    nlinarith [hsmall, hpowle, hq_nonneg]
  have hrowbound : (∑ j, s.F t i j) ≤ 4 * C ^ 2 := by
    have hCnonneg : 0 ≤ C := le_trans zero_le_one hC
    nlinarith [hrow, hq_upper]
  have hrawbound : ‖s.rawLag i‖ ≤ 5 * C ^ 2 * power t beta := by
    calc
      ‖s.rawLag i‖ ≤ power t beta * (1 + ∑ j, s.F t i j) := hraw
      _ ≤ power t beta * (1 + 4 * C ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hrowbound]) hpow0
      _ ≤ 5 * C ^ 2 * power t beta := by
        have hfactor : 1 + 4 * C ^ 2 ≤ 5 * C ^ 2 := by nlinarith [sq_nonneg (C - 1)]
        calc
          power t beta * (1 + 4 * C ^ 2) = (1 + 4 * C ^ 2) * power t beta := by ring
          _ ≤ 5 * C ^ 2 * power t beta := mul_le_mul_of_nonneg_right hfactor hpow0
  have hqpbound : |s.q i - s.p i| ≤ 5 * C ^ 2 * power t beta := hqp.trans hrawbound
  have hg : ‖s.g i i‖ ≤ 6 * C ^ 2 := by
    have hr := (hs.broad i).1
    have hsum : s.g i i = s.r i + s.rawLag i := by
      simp [State.rawLag]
    rw [hsum]
    calc
      ‖s.r i + s.rawLag i‖ ≤ ‖s.r i‖ + ‖s.rawLag i‖ := norm_add_le _ _
      _ ≤ C + 5 * C ^ 2 * power t beta := add_le_add hr hrawbound
      _ ≤ 6 * C ^ 2 := by nlinarith [hpowle, hC]
  have hdiag : ‖s.h t i i‖ ≤ 6 * C ^ 2 * Real.sqrt t := by
    change ‖(Real.sqrt t : ℂ) * s.g i i‖ ≤ 6 * C ^ 2 * Real.sqrt t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt t * ‖s.g i i‖ ≤ Real.sqrt t * (6 * C ^ 2) :=
        mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)
      _ = 6 * C ^ 2 * Real.sqrt t := by ring
  have hC2C3 : C ^ 2 ≤ C ^ 3 := by
    calc
      C ^ 2 = C ^ 2 * 1 := by ring
      _ ≤ C ^ 2 * C := mul_le_mul_of_nonneg_left hC (sq_nonneg C)
      _ = C ^ 3 := by ring
  refine ⟨hrawbound.trans ?_, hqpbound.trans ?_, ?_, hdiag.trans ?_,hg⟩
  · exact mul_le_mul_of_nonneg_right (by nlinarith [hC2C3]) hpow0
  · exact mul_le_mul_of_nonneg_right (by nlinarith [hC2C3]) hpow0
  · nlinarith [hrowbound, hC2C3]
  · exact mul_le_mul_of_nonneg_right (by nlinarith [hC2C3]) (Real.sqrt_nonneg t)

end AndersonAC.S45.Initial
