module

public import AndersonAC.S45.JParts.Reindex

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

theorem weighted_l2sq_mulVec_le_opNorm_sq {P : Type*} [Fintype P] [DecidableEq P]
    (A : AndersonAC.S45.CMat P) (u : P → ℂ) :
    AndersonAC.S45.l2sq (A *ᵥ u) ≤ ‖A‖ ^ 2 * AndersonAC.S45.l2sq u := by
  have hnormSq (x : P → ℂ) : ‖WithLp.toLp 2 x‖ ^ 2 = AndersonAC.S45.l2sq x := by
    rw [PiLp.norm_eq_of_L2]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (‖x i‖))]
    rfl
  have hnorm : ‖WithLp.toLp 2 (A *ᵥ u)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 u‖ := by
    have h :=
      (Matrix.toEuclideanCLM (n := P) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 u)
    simpa [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] using h
  calc
    AndersonAC.S45.l2sq (A *ᵥ u) = ‖WithLp.toLp 2 (A *ᵥ u)‖ ^ 2 := (hnormSq _).symm
    _ ≤ (‖A‖ * ‖WithLp.toLp 2 u‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hnorm
    _ = ‖A‖ ^ 2 * AndersonAC.S45.l2sq u := by rw [mul_pow, hnormSq]

open AndersonAC.S45

/-- Two Cauchy--Schwarz estimates give the fourth-power version of the
row Hölder estimate, without taking roots. -/
theorem fourth_weighted_sum_bound {P : Type*} [Fintype P]
    (a b : P → ℝ) (H B L : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hrow : (∑ j, a j ^ 4) ≤ H)
    (hmax : ∀ j, b j ≤ B) (hl2 : (∑ j, b j ^ 2) ≤ L) :
    (∑ j, a j ^ 3 * b j) ^ 4 ≤ H ^ 3 * B ^ 2 * L := by
  classical
  let T := ∑ j, a j ^ 2 * b j ^ 2
  have hT : 0 ≤ T := Finset.sum_nonneg fun j _ => by positivity
  have hcs₁ : (∑ j, a j ^ 3 * b j) ^ 2 ≤ H * T := by
    calc
      _ = (∑ j, (a j ^ 2) * (a j * b j)) ^ 2 := by
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ (∑ j, (a j ^ 2) ^ 2) * (∑ j, (a j * b j) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j, a j ^ 4) * T := by simp [T, mul_pow, ← pow_mul]
      _ ≤ H * T := mul_le_mul_of_nonneg_right hrow hT
  have hb4 : (∑ j, b j ^ 4) ≤ B ^ 2 * L := by
    calc
      _ ≤ ∑ j, B ^ 2 * b j ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hs := (sq_le_sq₀ (hb j) hB).2 (hmax j)
        nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (b j))]
      _ = B ^ 2 * ∑ j, b j ^ 2 := by rw [Finset.mul_sum]
      _ ≤ B ^ 2 * L := mul_le_mul_of_nonneg_left hl2 (sq_nonneg B)
  have hcs₂ : T ^ 2 ≤ H * (B ^ 2 * L) := by
    calc
      T ^ 2 ≤ (∑ j, (a j ^ 2) ^ 2) * (∑ j, (b j ^ 2) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j, a j ^ 4) * (∑ j, b j ^ 4) := by simp [← pow_mul]
      _ ≤ H * (B ^ 2 * L) := mul_le_mul hrow hb4
        (Finset.sum_nonneg fun j _ => by positivity) hH
  calc
    _ = ((∑ j, a j ^ 3 * b j) ^ 2) ^ 2 := by ring
    _ ≤ (H * T) ^ 2 := by gcongr
    _ = H ^ 2 * T ^ 2 := by ring
    _ ≤ H ^ 2 * (H * (B ^ 2 * L)) :=
      mul_le_mul_of_nonneg_left hcs₂ (sq_nonneg H)
    _ = H ^ 3 * B ^ 2 * L := by ring

/-- The restored signed contraction has both an entrywise and an L² row
bound. The latter retains the operator cancellation of the Green matrix. -/
theorem mean_contraction_row_bounds {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (μ : P → ℂ) (i : P) (A m : ℝ)
    (hsym : s.g.IsSymm) (hA : 0 ≤ A) (hm : 0 ≤ m)
    (hrow : ∀ r, (∑ j, s.F t r j) ≤ A) (hμ : ∀ x, ‖μ x‖ ≤ m) :
    let B := fun j => ∑ x, μ x * s.h t i x * s.h t x j
    (∀ j, ‖B j‖ ≤ m * A) ∧ l2sq B ≤ ‖s.h t‖ ^ 2 * m ^ 2 * A := by
  classical
  dsimp only
  have hsymh : ∀ x j, s.h t x j = s.h t j x := by
    intro x j
    simp [AndersonAC.S45.State.h, hsym.apply x j]
  constructor
  · intro j
    have hcs : (∑ x, ‖s.h t i x‖ * ‖s.h t x j‖) ^ 2 ≤ A ^ 2 := by
      calc
        _ ≤ (∑ x, ‖s.h t i x‖ ^ 2) * (∑ x, ‖s.h t x j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ x, s.F t i x) * (∑ x, s.F t j x) := by
          simp only [hsymh, AndersonAC.S45.State.F, entryAbsSquare]
        _ ≤ A * A := mul_le_mul (hrow i) (hrow j)
          (Finset.sum_nonneg fun x _ => by simp [AndersonAC.S45.State.F, entryAbsSquare]) hA
        _ = A ^ 2 := by ring
    have hsum : (∑ x, ‖s.h t i x‖ * ‖s.h t x j‖) ≤ A := by
      exact (sq_le_sq₀ (Finset.sum_nonneg fun x _ => by positivity) hA).1 hcs
    calc
      _ ≤ ∑ x, ‖μ x * s.h t i x * s.h t x j‖ := norm_sum_le _ _
      _ ≤ ∑ x, m * (‖s.h t i x‖ * ‖s.h t x j‖) := by
        apply Finset.sum_le_sum
        intro x _
        simp only [norm_mul]
        calc
          _ ≤ m * ‖s.h t i x‖ * ‖s.h t x j‖ := by gcongr; exact hμ x
          _ = _ := by ring
      _ = m * ∑ x, ‖s.h t i x‖ * ‖s.h t x j‖ := by rw [Finset.mul_sum]
      _ ≤ m * A := mul_le_mul_of_nonneg_left hsum hm
  · have hvec : (fun j => ∑ x, μ x * s.h t i x * s.h t x j) =
        s.h t *ᵥ (fun x => μ x * s.h t i x) := by
      funext j
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro x _
      rw [hsymh x j]
      ring
    have hv : l2sq (fun x => μ x * s.h t i x) ≤ m ^ 2 * A := by
      calc
        _ ≤ ∑ x, m ^ 2 * s.F t i x := by
          unfold l2sq
          apply Finset.sum_le_sum
          intro x _
          change ‖μ x * s.h t i x‖ ^ 2 ≤ m ^ 2 * ‖s.h t i x‖ ^ 2
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq₀ (norm_nonneg _) hm).2 (hμ x)) (sq_nonneg _)
        _ = m ^ 2 * ∑ x, s.F t i x := by rw [Finset.mul_sum]
        _ ≤ m ^ 2 * A := mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg m)
    rw [hvec]
    calc
      _ ≤ ‖s.h t‖ ^ 2 * l2sq (fun x => μ x * s.h t i x) :=
        weighted_l2sq_mulVec_le_opNorm_sq _ _
      _ ≤ ‖s.h t‖ ^ 2 * (m ^ 2 * A) :=
        mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = _ := by ring

/-- The exponents leave enough room for the signed fourth-order mean. -/
theorem fourth_mean_power_budget {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    rowCap t ^ 3 * t * power t AndersonAC.S45.beta ^ 4 ≤
      rowCap t ^ 4 * power t kappa ^ 4 := by
  have hleft : rowCap t ^ 3 * t * power t AndersonAC.S45.beta ^ 4 =
      power t (3 * (1 + delta) + 1 + 4 * AndersonAC.S45.beta) := by
    change (t ^ (1 + delta)) ^ 3 * t * (t ^ AndersonAC.S45.beta) ^ 4 =
      t ^ (3 * (1 + delta) + 1 + 4 * AndersonAC.S45.beta)
    calc
      _ = t ^ ((1 + delta) * (3 : ℕ)) * t ^ (1 : ℝ) *
          t ^ (AndersonAC.S45.beta * (4 : ℕ)) := by
        rw [Real.rpow_mul_natCast ht.le, Real.rpow_mul_natCast ht.le, Real.rpow_one]
      _ = t ^ (((1 + delta) * 3 + 1) + AndersonAC.S45.beta * 4) := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht]
        norm_num
      _ = _ := by congr 1; ring
  have hright : rowCap t ^ 4 * power t kappa ^ 4 =
      power t (4 * (1 + delta) + 4 * kappa) := by
    change (t ^ (1 + delta)) ^ 4 * (t ^ kappa) ^ 4 =
      t ^ (4 * (1 + delta) + 4 * kappa)
    rw [← Real.rpow_mul_natCast ht.le (1 + delta) 4,
      ← Real.rpow_mul_natCast ht.le kappa 4, ← Real.rpow_add ht]
    congr 1
    ring
  rw [hleft, hright]
  exact Real.rpow_le_rpow_of_exponent_ge ht ht1
    (by norm_num [AndersonAC.S45.beta, delta, kappa])

theorem fourth_restored_linear_mean_bound {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t C A M : ℝ) (μ : P → ℂ) (i : P)
    (ht : 0 < t) (ht1 : t ≤ 1) (hC : 0 < C) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hsym : s.g.IsSymm) (hward : s.ward t) (hp : ∀ j, 1 / C ≤ s.p j)
    (hrow : ∀ r, (∑ j, s.F t r j) ≤ A)
    (hfourth : (∑ j, ‖s.h t i j‖ ^ 4) ≤ rowCap t)
    (hμ : ∀ x, ‖μ x‖ ≤ M * Real.sqrt t * power t AndersonAC.S45.beta) :
    (∑ j, ‖s.h t i j‖ ^ 3 *
      ‖∑ x, μ x * s.h t i x * s.h t x j‖) ≤
        (C ^ 2 * A ^ 3 * M ^ 4 + 1) * rowCap t * power t kappa := by
  classical
  let B := fun j => ∑ x, μ x * s.h t i x * s.h t x j
  let m := M * Real.sqrt t * power t AndersonAC.S45.beta
  have hm : 0 ≤ m := by dsimp [m, power]; positivity
  obtain ⟨hmax, hl2⟩ := mean_contraction_row_bounds s t μ i A m hsym hA hm hrow hμ
  have hop := ward_h_operator_bound s t C ht hC hsym hward hp
  have hop2 : ‖s.h t‖ ^ 2 ≤ C ^ 2 / t := by
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ C / Real.sqrt t)).2 hop
    simpa [div_pow, Real.sq_sqrt ht.le] using hs
  have hrowpos : 0 ≤ rowCap t := (Real.rpow_pos_of_pos ht _).le
  have hsum4 := fourth_weighted_sum_bound
    (fun j => ‖s.h t i j‖) (fun j => ‖B j‖) (rowCap t) (m * A)
    (‖s.h t‖ ^ 2 * m ^ 2 * A) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (by positivity) hrowpos (by positivity) hfourth hmax hl2
  have hcoeff : rowCap t ^ 3 * (m * A) ^ 2 * (‖s.h t‖ ^ 2 * m ^ 2 * A) ≤
      (C ^ 2 * A ^ 3 * M ^ 4) * (rowCap t ^ 3 * t * power t AndersonAC.S45.beta ^ 4) := by
    calc
      _ = ‖s.h t‖ ^ 2 * (rowCap t ^ 3 * m ^ 4 * A ^ 3) := by ring
      _ ≤ (C ^ 2 / t) * (rowCap t ^ 3 * m ^ 4 * A ^ 3) :=
        mul_le_mul_of_nonneg_right hop2 (by positivity)
      _ = _ := by
        dsimp [m]
        have hsqrt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have hsqrt4 : Real.sqrt t ^ 4 = t ^ 2 := by
          calc
            _ = (Real.sqrt t ^ 2) ^ 2 := by ring
            _ = _ := by rw [hsqrt]
        simp only [mul_pow, hsqrt4]
        field_simp
        <;> ring
  let Q := C ^ 2 * A ^ 3 * M ^ 4
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hD : Q ≤ (Q + 1) ^ 4 := by
    nlinarith [pow_nonneg hQ 3, pow_nonneg hQ 4]
  have hbound4 : (∑ j, ‖s.h t i j‖ ^ 3 * ‖B j‖) ^ 4 ≤
      ((Q + 1) * rowCap t * power t kappa) ^ 4 := by
    calc
      _ ≤ Q * (rowCap t ^ 3 * t * power t AndersonAC.S45.beta ^ 4) := hsum4.trans hcoeff
      _ ≤ Q * (rowCap t ^ 4 * power t kappa ^ 4) :=
        mul_le_mul_of_nonneg_left (fourth_mean_power_budget ht ht1) hQ
      _ ≤ (Q + 1) ^ 4 * (rowCap t ^ 4 * power t kappa ^ 4) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by ring
  have htarget : 0 ≤ (Q + 1) * rowCap t * power t kappa := by
    exact mul_nonneg (mul_nonneg (by positivity) hrowpos) (Real.rpow_pos_of_pos ht _).le
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun j _ => by positivity)
    htarget (by decide : (4 : ℕ) ≠ 0)).1 hbound4

def fourthCoeff {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : State P) (cols : Finset P) (i x : P) : ℂ :=
  if i = x then 0 else ∑ j ∈ cols.erase x,
    ((‖s.h t i j‖ ^ 2 : ℝ) : ℂ) * star (s.h t i j) * s.h t i x * s.h t x j

theorem fourth_increment_remainder_bound' (a b : ℂ) :
    |‖a - b‖ ^ 4 - ‖a‖ ^ 4 +
      4 * (((‖a‖ ^ 2 : ℝ) : ℂ) * star a * b).re| ≤
        8 * ‖a‖ ^ 2 * ‖b‖ ^ 2 + 3 * ‖b‖ ^ 4 := by
  have heq : (((‖a‖ ^ 2 : ℝ) : ℂ) * star a * b).re =
      ‖a‖ ^ 2 * (a * star b).re := by
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [heq]
  simpa only [mul_assoc] using fourth_increment_remainder_bound a b

theorem fourthProxy_remainder_bound {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : State P) (cols : Finset P) (i x : P) (ξ G H : ℝ)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hγ : ‖gamma t s x ξ‖ ≤ G)
    (hrow : (∑ j, s.F t x j ^ 2) ≤ H) :
    |fourthProxy t s cols i x ξ + 4 * (gamma t s x ξ * fourthCoeff t s cols i x).re| ≤
      8 * G ^ 2 * s.F t i x * (∑ j, s.F t i j * s.F t x j) +
        3 * G ^ 4 * s.F t i x ^ 2 * H := by
  classical
  have hF : ∀ a b, 0 ≤ s.F t a b := fun a b => sq_nonneg _
  by_cases hix : i = x
  · simp only [fourthProxy, fourthCoeff, if_pos hix, mul_zero, Complex.zero_re, add_zero, abs_zero]
    have hf := hF i x
    have hc : 0 ≤ ∑ j, s.F t i j * s.F t x j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hF i j) (hF x j)
    positivity
  · have heq : fourthProxy t s cols i x ξ +
        4 * (gamma t s x ξ * fourthCoeff t s cols i x).re =
        ∑ j ∈ cols.erase x, (‖s.h t i j - gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 4 -
          ‖s.h t i j‖ ^ 4 + 4 *
          (((‖s.h t i j‖ ^ 2 : ℝ) : ℂ) * star (s.h t i j) *
            (gamma t s x ξ * s.h t i x * s.h t x j)).re) := by
      simp only [fourthProxy, fourthCoeff, if_neg hix, Finset.mul_sum,
        Complex.re_sum, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 2
      ring
    rw [heq]
    calc
      _ ≤ ∑ j ∈ cols.erase x,
          |‖s.h t i j - gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 4 -
            ‖s.h t i j‖ ^ 4 + 4 *
            (((‖s.h t i j‖ ^ 2 : ℝ) : ℂ) * star (s.h t i j) *
              (gamma t s x ξ * s.h t i x * s.h t x j)).re| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ cols.erase x,
          (8 * G ^ 2 * s.F t i x * (s.F t i j * s.F t x j) +
            3 * G ^ 4 * s.F t i x ^ 2 * s.F t x j ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        have hb : ‖gamma t s x ξ * s.h t i x * s.h t x j‖ ≤
            G * ‖s.h t i x‖ * ‖s.h t x j‖ := by
          simp only [norm_mul]
          gcongr
        calc
          _ ≤ 8 * ‖s.h t i j‖ ^ 2 * ‖gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 2 +
              3 * ‖gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 4 :=
            fourth_increment_remainder_bound' _ _
          _ ≤ 8 * ‖s.h t i j‖ ^ 2 * (G * ‖s.h t i x‖ * ‖s.h t x j‖) ^ 2 +
              3 * (G * ‖s.h t i x‖ * ‖s.h t x j‖) ^ 4 := by gcongr
          _ = _ := by dsimp [AndersonAC.S45.State.F, entryAbsSquare]; ring
      _ ≤ ∑ j,
          (8 * G ^ 2 * s.F t i x * (s.F t i j * s.F t x j) +
            3 * G ^ 4 * s.F t i x ^ 2 * s.F t x j ^ 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro j _ _
        have := hF i x
        have := hF i j
        have := hF x j
        positivity
      _ = 8 * G ^ 2 * s.F t i x * (∑ j, s.F t i j * s.F t x j) +
          3 * G ^ 4 * s.F t i x ^ 2 * (∑ j, s.F t x j ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by gcongr

theorem fourthCoeff_restore {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : State P) (cols : Finset P) (i x : P) (hix : i ≠ x) :
    fourthCoeff t s cols i x =
      (∑ j ∈ cols, ((‖s.h t i j‖ ^ 2 : ℝ) : ℂ) * star (s.h t i j) *
        s.h t i x * s.h t x j) -
      (if x ∈ cols then ((s.F t i x ^ 2 : ℝ) : ℂ) * s.h t x x else 0) := by
  classical
  unfold fourthCoeff
  rw [if_neg hix]
  have hx : ((‖s.h t i x‖ ^ 2 : ℝ) : ℂ) * star (s.h t i x) * s.h t i x * s.h t x x =
      ((s.F t i x ^ 2 : ℝ) : ℂ) * s.h t x x := by
    have hs : star (s.h t i x) * s.h t i x = ((‖s.h t i x‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' (s.h t i x)
    change _ = (((‖s.h t i x‖ ^ 2) ^ 2 : ℝ) : ℂ) * s.h t x x
    rw [mul_assoc ((‖s.h t i x‖ ^ 2 : ℝ) : ℂ), hs]
    push_cast
    ring
  by_cases hxcols : x ∈ cols
  · rw [if_pos hxcols, ← hx]
    exact Finset.sum_erase_eq_sub hxcols
  · simp [Finset.erase_eq_of_notMem hxcols, hxcols]

theorem fourthCoeff_sum_bound {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : State P) (cols : Finset P) (i : P) (μ : P → ℂ)
    (m d H : ℝ) (hm : 0 ≤ m) (hd : 0 ≤ d) (hH : 0 ≤ H)
    (hμ : ∀ x, ‖μ x‖ ≤ m) (hzero : μ i = 0)
    (hdiag : ∀ x, ‖s.h t x x‖ ≤ d)
    (hrow : (∑ x, ‖s.h t i x‖ ^ 4) ≤ H) :
    ‖∑ x, μ x * fourthCoeff t s cols i x‖ ≤
      (∑ j, ‖s.h t i j‖ ^ 3 * ‖∑ x, μ x * s.h t i x * s.h t x j‖) + m * d * H := by
  classical
  let c := fun j => ((‖s.h t i j‖ ^ 2 : ℝ) : ℂ) * star (s.h t i j)
  let e := fun x => if x ∈ cols then ((s.F t i x ^ 2 : ℝ) : ℂ) * s.h t x x else 0
  have hrestore : ∀ x, μ x * fourthCoeff t s cols i x =
      μ x * (∑ j ∈ cols, c j * s.h t i x * s.h t x j) - μ x * e x := by
    intro x
    by_cases hix : i = x
    · subst x
      simp [hzero]
    · rw [fourthCoeff_restore t s cols i x hix]
      dsimp [c, e]
      ring
  have hswap : (∑ x, μ x * ∑ j ∈ cols, c j * s.h t i x * s.h t x j) =
      ∑ j ∈ cols, c j * ∑ x, μ x * s.h t i x * s.h t x j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have herr : ‖∑ x, μ x * e x‖ ≤ m * d * H := by
    calc
      _ ≤ ∑ x, ‖μ x * e x‖ := norm_sum_le _ _
      _ ≤ ∑ x, m * d * ‖s.h t i x‖ ^ 4 := by
        apply Finset.sum_le_sum
        intro x _
        dsimp [e]
        split_ifs with hx
        · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg (s.F t i x))]
          change ‖μ x‖ * ((‖s.h t i x‖ ^ 2) ^ 2 * ‖s.h t x x‖) ≤ _
          calc
            _ ≤ m * ((‖s.h t i x‖ ^ 2) ^ 2 * d) := by gcongr; exact hμ x; exact hdiag x
            _ = _ := by ring
        · simp only [mul_zero, norm_zero]
          positivity
      _ = m * d * ∑ x, ‖s.h t i x‖ ^ 4 := by rw [Finset.mul_sum]
      _ ≤ m * d * H := mul_le_mul_of_nonneg_left hrow (by positivity)
  calc
    _ = ‖(∑ j ∈ cols, c j * ∑ x, μ x * s.h t i x * s.h t x j) -
        ∑ x, μ x * e x‖ := by simp only [hrestore, Finset.sum_sub_distrib, hswap]
    _ ≤ ‖∑ j ∈ cols, c j * ∑ x, μ x * s.h t i x * s.h t x j‖ +
        ‖∑ x, μ x * e x‖ := norm_sub_le _ _
    _ ≤ (∑ j ∈ cols, ‖c j * ∑ x, μ x * s.h t i x * s.h t x j‖) + m * d * H :=
      add_le_add (norm_sum_le _ _) herr
    _ = (∑ j ∈ cols, ‖s.h t i j‖ ^ 3 *
        ‖∑ x, μ x * s.h t i x * s.h t x j‖) + m * d * H := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_succ]
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ cols)
        (fun j _ _ => by positivity)

theorem fourthProxy_integral_remainder_bound {P Ω : Type*}
    [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State P)
    (cols : Finset P) (i x : P) (ξ : Ω → ℝ) (G H : ℝ)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hξ : Measurable ξ)
    (hγ : ∀ᵐ ω ∂μ, ‖gamma t s x (ξ ω)‖ ≤ G)
    (hrow : (∑ j, s.F t x j ^ 2) ≤ H) :
    |(∫ ω, fourthProxy t s cols i x (ξ ω) ∂μ) +
      4 * ((∫ ω, gamma t s x (ξ ω) ∂μ) * fourthCoeff t s cols i x).re| ≤
        8 * G ^ 2 * s.F t i x * (∑ j, s.F t i j * s.F t x j) +
          3 * G ^ 4 * s.F t i x ^ 2 * H := by
  classical
  let γ := fun ω => gamma t s x (ξ ω)
  let Q := fun ω => fourthProxy t s cols i x (ξ ω)
  let L := fun ω => 4 * (γ ω * fourthCoeff t s cols i x).re
  let R := fun ω => Q ω + L ω
  let K := 8 * G ^ 2 * s.F t i x * (∑ j, s.F t i j * s.F t x j) +
    3 * G ^ 4 * s.F t i x ^ 2 * H
  have hγm : Measurable γ := by dsimp [γ, gamma]; fun_prop
  have hγI : Integrable γ μ := Integrable.of_bound hγm.aestronglyMeasurable G hγ
  have hLm : Measurable L := by dsimp [L]; fun_prop
  have hLI : Integrable L μ := ((hγI.mul_const _).re).const_mul _
  have hQm : Measurable Q := by
    dsimp [Q, fourthProxy]
    change Measurable (fun ω => if i = x then 0 else
      ∑ j ∈ cols.erase x, (‖s.h t i j - γ ω * s.h t i x * s.h t x j‖ ^ 4 - ‖s.h t i j‖ ^ 4))
    split_ifs
    · fun_prop
    · fun_prop
  have hb : ∀ᵐ ω ∂μ, ‖R ω‖ ≤ K := by
    filter_upwards [hγ] with ω hω
    simpa only [Real.norm_eq_abs] using
      fourthProxy_remainder_bound t s cols i x (ξ ω) G H hG hH hω hrow
  have hRm : Measurable R := hQm.add hLm
  have hRI : Integrable R μ := Integrable.of_bound hRm.aestronglyMeasurable K hb
  have hQI : Integrable Q μ := by
    have heq : Q = fun ω => R ω - L ω := by funext ω; dsimp [R]; ring
    rw [heq]
    exact hRI.sub hLI
  have hK : 0 ≤ K := by
    have hf : 0 ≤ s.F t i x := sq_nonneg _
    have hc : 0 ≤ ∑ j, s.F t i j * s.F t x j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    dsimp [K]
    positivity
  have hbound := ae_bound_integral_norm μ R K hRI hK hb
  have hLint : (∫ ω, L ω ∂μ) = 4 * ((∫ ω, γ ω ∂μ) * fourthCoeff t s cols i x).re := by
    dsimp [L]
    have hre := integral_re (𝕜 := ℂ) (hγI.mul_const (fourthCoeff t s cols i x))
    change (∫ ω, (γ ω * fourthCoeff t s cols i x).re ∂μ) =
      (∫ ω, γ ω * fourthCoeff t s cols i x ∂μ).re at hre
    rw [integral_const_mul, hre, integral_mul_const]
  simpa only [R, integral_add hQI hLI, hLint, Real.norm_eq_abs] using hbound

theorem fourthProxy_mean_matrix_bound {P Ω : Type*}
    [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State P)
    (cols S : Finset P) (i : P) (ξ : P → Ω → ℝ) (G H : ℝ)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hsym : s.g.IsSymm)
    (hξ : ∀ x ∈ S, Measurable (ξ x))
    (hγ : ∀ x ∈ S, ∀ᵐ ω ∂μ, ‖gamma t s x (ξ x ω)‖ ≤ G)
    (hrow : ∀ x, (∑ j, s.F t x j ^ 2) ≤ H) :
    |∑ x ∈ S, ∫ ω, fourthProxy t s cols i x (ξ x ω) ∂μ| ≤
      4 * ‖∑ x ∈ S, (∫ ω, gamma t s x (ξ x ω) ∂μ) * fourthCoeff t s cols i x‖ +
        8 * G ^ 2 * (s.F t ^ 3) i i + 3 * G ^ 4 * H ^ 2 := by
  classical
  let a := fun x => ∫ ω, fourthProxy t s cols i x (ξ x ω) ∂μ
  let b := fun x => (∫ ω, gamma t s x (ξ x ω) ∂μ) * fourthCoeff t s cols i x
  let E := fun x => 8 * G ^ 2 * s.F t i x * (∑ j, s.F t i j * s.F t x j) +
    3 * G ^ 4 * s.F t i x ^ 2 * H
  have hF : ∀ a b, 0 ≤ s.F t a b := fun _ _ => sq_nonneg _
  have hFs : (s.F t).IsSymm := by
    apply Matrix.IsSymm.ext
    intro x y
    simp [AndersonAC.S45.State.F, entryAbsSquare, AndersonAC.S45.State.h, hsym.apply y x]
  have hE : ∀ x, 0 ≤ E x := by
    intro x
    have hf := hF i x
    have hc := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hF i j) (hF x j))
    dsimp [E]
    positivity
  have herr : |∑ x ∈ S, (a x + 4 * (b x).re)| ≤
      8 * G ^ 2 * (s.F t ^ 3) i i + 3 * G ^ 4 * H ^ 2 := by
    calc
      _ ≤ ∑ x ∈ S, |a x + 4 * (b x).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ S, E x := by
        apply Finset.sum_le_sum
        intro x hx
        exact fourthProxy_integral_remainder_bound μ t s cols i x (ξ x) G H
          hG hH (hξ x hx) (hγ x hx) (hrow x)
      _ ≤ ∑ x, E x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => hE x)
      _ = 8 * G ^ 2 * (s.F t ^ 3) i i + 3 * G ^ 4 * H * (∑ x, s.F t i x ^ 2) := by
        dsimp [E]
        simp only [Finset.sum_add_distrib]
        rw [← row_correlation_eq_cube (s.F t) hFs i]
        congr 1
        · simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
        · simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      _ ≤ _ := by
        apply add_le_add le_rfl
        calc
          _ ≤ 3 * G ^ 4 * H * H := mul_le_mul_of_nonneg_left (hrow i) (by positivity)
          _ = _ := by ring
  have hsum : (∑ x ∈ S, (a x + 4 * (b x).re)) =
      (∑ x ∈ S, a x) + 4 * (∑ x ∈ S, b x).re := by
    simp only [Finset.sum_add_distrib, Complex.re_sum, Finset.mul_sum]
  rw [hsum] at herr
  have hreal : |(∑ x ∈ S, b x).re| ≤ ‖∑ x ∈ S, b x‖ := Complex.abs_re_le_norm _
  have htriangle := abs_sub ( (∑ x ∈ S, a x) + 4 * (∑ x ∈ S, b x).re)
    (4 * (∑ x ∈ S, b x).re)
  rw [add_sub_cancel_right, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htriangle
  linarith

end AndersonAC.AgentS45
