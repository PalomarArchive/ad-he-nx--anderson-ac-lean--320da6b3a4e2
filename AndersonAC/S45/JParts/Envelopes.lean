module

public import AndersonAC.S45.JParts.Gamma

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

/-- A scalar fourth-power perturbation bound used in the proxy expansion. -/
theorem fourth_increment_abs_bound (a b : ℂ) :
    |‖a - b‖ ^ 4 - ‖a‖ ^ 4| ≤
      4 * ‖a‖ ^ 3 * ‖b‖ + 6 * ‖a‖ ^ 2 * ‖b‖ ^ 2 +
        4 * ‖a‖ * ‖b‖ ^ 3 + ‖b‖ ^ 4 := by
  let x : ℝ := ‖a - b‖
  let y : ℝ := ‖a‖
  let z : ℝ := ‖b‖
  have hx : 0 ≤ x := by simp [x]
  have hy : 0 ≤ y := by simp [y]
  have hz : 0 ≤ z := by simp [z]
  have hxy : |x - y| ≤ z := by
    apply abs_le.mpr
    constructor
    · have h := norm_add_le (a - b) b
      have heq : (a - b) + b = a := by abel
      rw [heq] at h
      change y ≤ x + z at h
      dsimp only [x, y, z]
      linarith
    · have h := norm_sub_le a b
      change x ≤ y + z at h
      dsimp only [x, y, z]
      linarith
  have hxy' : x ≤ y + z := by
    have h := abs_le.mp hxy
    linarith
  have hx3 : x ^ 3 ≤ (y + z) ^ 3 := by gcongr
  have hx2y : x ^ 2 * y ≤ (y + z) ^ 2 * y := by gcongr
  have hxy2 : x * y ^ 2 ≤ (y + z) * y ^ 2 := by gcongr
  have hpoly :
      x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 ≤
        (y + z) ^ 3 + (y + z) ^ 2 * y + (y + z) * y ^ 2 + y ^ 3 := by
    linarith
  have hfac : x ^ 4 - y ^ 4 =
      (x - y) * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) := by ring
  have hpoly_nonneg : 0 ≤ x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by positivity
  calc
    |x ^ 4 - y ^ 4| = |x - y| *
        (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) := by
          rw [hfac, abs_mul, abs_of_nonneg hpoly_nonneg]
    _ ≤ z * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) :=
          mul_le_mul_of_nonneg_right hxy hpoly_nonneg
    _ ≤ z * ((y + z) ^ 3 + (y + z) ^ 2 * y +
          (y + z) * y ^ 2 + y ^ 3) := by gcongr
    _ = 4 * y ^ 3 * z + 6 * y ^ 2 * z ^ 2 +
          4 * y * z ^ 3 + z ^ 4 := by ring
    _ = 4 * ‖a‖ ^ 3 * ‖b‖ + 6 * ‖a‖ ^ 2 * ‖b‖ ^ 2 +
          4 * ‖a‖ * ‖b‖ ^ 3 + ‖b‖ ^ 4 := by rfl

/-- The first-order term in the fourth-power expansion has a quadratic
remainder. -/
theorem fourth_increment_remainder_bound (a b : ℂ) :
    |‖a - b‖ ^ 4 - ‖a‖ ^ 4 +
        4 * ‖a‖ ^ 2 * (a * star b).re| ≤
      8 * ‖a‖ ^ 2 * ‖b‖ ^ 2 + 3 * ‖b‖ ^ 4 := by
  let A : ℝ := ‖a‖
  let B : ℝ := ‖b‖
  let c : ℝ := (a * star b).re
  have hA : 0 ≤ A := by simp [A]
  have hB : 0 ≤ B := by simp [B]
  have hc : |c| ≤ A * B := by
    dsimp [c, A, B]
    calc
      |(a * star b).re| ≤ ‖a * star b‖ :=
        RCLike.abs_re_le_norm (K := ℂ) (a * star b)
      _ = ‖a‖ * ‖b‖ := by simp [norm_mul]
  have hnormSq : ‖a - b‖ ^ 2 = A ^ 2 + B ^ 2 - 2 * c := by
    dsimp [A, B, c]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hid : ‖a - b‖ ^ 4 - A ^ 4 + 4 * A ^ 2 * c =
      2 * A ^ 2 * B ^ 2 + B ^ 4 - 4 * B ^ 2 * c + 4 * c ^ 2 := by
    calc
      ‖a - b‖ ^ 4 - A ^ 4 + 4 * A ^ 2 * c =
          (‖a - b‖ ^ 2) ^ 2 - A ^ 4 + 4 * A ^ 2 * c := by ring
      _ = (A ^ 2 + B ^ 2 - 2 * c) ^ 2 - A ^ 4 + 4 * A ^ 2 * c := by
          rw [hnormSq]
      _ = 2 * A ^ 2 * B ^ 2 + B ^ 4 - 4 * B ^ 2 * c + 4 * c ^ 2 := by ring
  have hab : 2 * A * B ^ 3 ≤ A ^ 2 * B ^ 2 + B ^ 4 := by
    nlinarith [sq_nonneg (A * B - B ^ 2)]
  have hupper : ‖a - b‖ ^ 4 - A ^ 4 + 4 * A ^ 2 * c ≤
      8 * A ^ 2 * B ^ 2 + 3 * B ^ 4 := by
    rw [hid]
    have hcLower : -(A * B) ≤ c := (abs_le.mp hc).1
    have hterm : -(B ^ 2 * c) ≤ A * B ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hcLower (sq_nonneg B)
      nlinarith [hmul]
    have hcc : c ^ 2 ≤ A ^ 2 * B ^ 2 := by
      have hAB : 0 ≤ A * B := mul_nonneg hA hB
      have hsquare : |c| ^ 2 ≤ (A * B) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg c) hAB).2 hc
      calc
        c ^ 2 = |c| ^ 2 := by rw [sq_abs]
        _ ≤ (A * B) ^ 2 := hsquare
        _ = A ^ 2 * B ^ 2 := by ring
    nlinarith [hab, hterm, hcc]
  have hlower : -(8 * A ^ 2 * B ^ 2 + 3 * B ^ 4) ≤
      ‖a - b‖ ^ 4 - A ^ 4 + 4 * A ^ 2 * c := by
    rw [hid]
    have hcUpper : c ≤ A * B := (abs_le.mp hc).2
    have hterm' : B ^ 2 * c ≤ A * B ^ 3 := by
      calc
        B ^ 2 * c ≤ B ^ 2 * (A * B) :=
          mul_le_mul_of_nonneg_left hcUpper (sq_nonneg B)
        _ = A * B ^ 3 := by ring
    nlinarith [hab, hterm', sq_nonneg c]
  have habs : |‖a - b‖ ^ 4 - A ^ 4 + 4 * A ^ 2 * c| ≤
      8 * A ^ 2 * B ^ 2 + 3 * B ^ 4 := abs_le.mpr ⟨hlower, hupper⟩
  simpa [A, B, c] using habs

/-- Pointwise absolute proxy increments reduce to the scalar expansion bound. -/
theorem fourthProxy_abs_le {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P)
    (C : Finset P) (i x : P) (ξ : ℝ) (hix : i ≠ x) :
    |AndersonAC.S45.fourthProxy t s C i x ξ| ≤
      Finset.sum (C.erase x) (fun j : P =>
        4 * ‖s.h t i j‖ ^ 3 *
            ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ +
          6 * ‖s.h t i j‖ ^ 2 *
            ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 2 +
          4 * ‖s.h t i j‖ *
            ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 3 +
          ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 4) := by
  unfold AndersonAC.S45.fourthProxy
  rw [if_neg hix]
  calc
    |Finset.sum (C.erase x) (fun j : P =>
        (‖s.h t i j - AndersonAC.S45.gamma t s x ξ *
            s.h t i x * s.h t x j‖ ^ 4 - ‖s.h t i j‖ ^ 4))| ≤
        Finset.sum (C.erase x) (fun j : P =>
          |‖s.h t i j - AndersonAC.S45.gamma t s x ξ *
              s.h t i x * s.h t x j‖ ^ 4 - ‖s.h t i j‖ ^ 4|) := by
            exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ Finset.sum (C.erase x) (fun j : P =>
          (4 * ‖s.h t i j‖ ^ 3 *
                ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ +
            6 * ‖s.h t i j‖ ^ 2 *
                ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 2 +
            4 * ‖s.h t i j‖ *
                ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 3 +
            ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 4)) := by
            apply Finset.sum_le_sum
            intro j hj
            exact fourth_increment_abs_bound (s.h t i j)
              (AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j)

/-- The weighted row correlation in the linear proxy stack is the diagonal
entry of the matrix cube. -/
theorem row_correlation_eq_cube {P : Type*} [Fintype P] [DecidableEq P]
    (F : Matrix P P ℝ) (hF : F.IsSymm) (i : P) :
    (∑ x, F i x * ∑ j, F i j * F x j) = (F ^ 3) i i := by
  classical
  have hsym : ∀ x y, F x y = F y x := by
    intro x y
    have h := congrFun (congrFun hF y) x
    simpa using h
  rw [pow_succ, pow_succ]
  simp only [Matrix.mul_apply, pow_one]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro j hj
  rw [hsym x j, hsym x i]
  ac_rfl

/-- The analytic prestate hypothesis directly supplies the row-cube estimate
needed after the preceding correlation identity. -/
theorem analytic_row_correlation_bound
    (hAnalytic : analyticPrestateHypothesis) (C : ℝ) (hC : 1 ≤ C) :
    ∃ A > 0, ∃ t0 > 0,
      ∀ (n : ℕ) (t : ℝ) (s : AndersonAC.S45.State (Fin n))
        (Λplus Wstar : AndersonAC.S45.Form (Fin n)) (i : Fin n),
        t < t0 → AndersonAC.S45.Prestate t C Λplus Wstar s →
        (∑ x, s.F t i x * ∑ j, s.F t i j * s.F t x j) ≤
          A * AndersonAC.S45.power t AndersonAC.S45.kappa *
            AndersonAC.S45.rowCap t := by
  obtain ⟨A, hApos, t0, ht0, hFacts⟩ := hAnalytic C hC
  refine ⟨A, hApos, t0, ht0, ?_⟩
  intro n t s Λplus Wstar i htt hPre
  have hFsym : (s.F t).IsSymm := by
    apply Matrix.IsSymm.ext
    intro x y
    simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare,
      AndersonAC.S45.State.h, Matrix.IsSymm.apply hPre.symmetric y x]
  rw [row_correlation_eq_cube (s.F t) hFsym i]
  exact (hFacts n t s Λplus Wstar htt hPre).2.2 i

/-- Cauchy--Schwarz turns the linear fourth-proxy envelope into the same
row-correlation controlled by `F³`. -/
theorem fourth_linear_envelope_stack_bound {P : Type*} [Fintype P] [DecidableEq P]
    (F : Matrix P P ℝ) (hFsym : F.IsSymm) (hFnonneg : ∀ i j, 0 ≤ F i j)
    (i : P) (S : Finset P) (G H K : ℝ)
    (hH : 0 ≤ H)
    (hrow : (∑ j, F i j ^ 2) ≤ H)
    (hcube : (F ^ 3) i i ≤ K) :
    (∑ x ∈ S,
      (4 * G * Real.sqrt (F i x) *
        (∑ j, F i j * Real.sqrt (F i j * F x j))) ^ 2) ≤
      16 * G ^ 2 * H * K := by
  classical
  let corr : P → ℝ := fun x => ∑ j, F i j * F x j
  let lin : P → ℝ := fun x =>
    4 * G * Real.sqrt (F i x) *
      (∑ j, F i j * Real.sqrt (F i j * F x j))
  have hcorr_nonneg : ∀ x, 0 ≤ corr x := by
    intro x
    dsimp [corr]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hFnonneg i j) (hFnonneg x j)
  have hsum_cauchy : ∀ x,
      (∑ j, F i j * Real.sqrt (F i j * F x j)) ^ 2 ≤
        (∑ j, F i j ^ 2) * corr x := by
    intro x
    dsimp [corr]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun j _ => sq_nonneg (F i j))
      (fun j _ => mul_nonneg (hFnonneg i j) (hFnonneg x j))
    intro j _
    have hprod : 0 ≤ F i j * F x j := mul_nonneg (hFnonneg i j) (hFnonneg x j)
    rw [mul_pow, Real.sq_sqrt hprod]
  have hlin_sq : ∀ x,
      lin x ^ 2 ≤ 16 * G ^ 2 * H * (F i x * corr x) := by
    intro x
    dsimp [lin]
    have hcs := hsum_cauchy x
    have hsqrt : (Real.sqrt (F i x)) ^ 2 = F i x :=
      Real.sq_sqrt (hFnonneg i x)
    have hcoef : 0 ≤ 16 * G ^ 2 * F i x :=
      mul_nonneg (by positivity) (hFnonneg i x)
    have hm := mul_le_mul_of_nonneg_left hcs hcoef
    have hrowCorr := mul_le_mul_of_nonneg_right hrow (hcorr_nonneg x)
    have hm2 := mul_le_mul_of_nonneg_left hrowCorr hcoef
    calc
      lin x ^ 2 = (4 * G) ^ 2 * (Real.sqrt (F i x)) ^ 2 *
          (∑ j, F i j * Real.sqrt (F i j * F x j)) ^ 2 := by
            dsimp [lin]
            ring
      _ = 16 * G ^ 2 * F i x *
          (∑ j, F i j * Real.sqrt (F i j * F x j)) ^ 2 := by
            rw [hsqrt]
            ring
      _ ≤ 16 * G ^ 2 * F i x *
          ((∑ j, F i j ^ 2) * corr x) := hm
      _ ≤ 16 * G ^ 2 * F i x * (H * corr x) := hm2
      _ = 16 * G ^ 2 * H * (F i x * corr x) := by ring
  calc
    (∑ x ∈ S, lin x ^ 2) ≤
        ∑ x ∈ S, 16 * G ^ 2 * H * (F i x * corr x) := by
          apply Finset.sum_le_sum
          intro x hx
          exact hlin_sq x
    _ ≤ ∑ x, 16 * G ^ 2 * H * (F i x * corr x) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          intro x hx _
          exact mul_nonneg (by positivity)
            (mul_nonneg (hFnonneg i x) (hcorr_nonneg x))
    _ = 16 * G ^ 2 * H * (F ^ 3) i i := by
          dsimp [corr]
          rw [← row_correlation_eq_cube F hFsym i]
          rw [← Finset.mul_sum]
    _ ≤ 16 * G ^ 2 * H * K := by
          exact mul_le_mul_of_nonneg_left hcube (by positivity)

/-- The linear term in the scalar fourth-power expansion, before summing its
remaining column, for a fixed row and candidate pivot. -/
def fourthLinearEnvelope {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (cols : Finset P)
    (i x : P) (ξ : ℝ) : ℝ :=
  ∑ j ∈ cols.erase x,
    4 * ‖s.h t i j‖ ^ 3 *
      ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖

/-- The actual linear fourth-proxy envelope has the square-stack bound from
the row fourth-power cap and the `F³` diagonal bound. -/
theorem fourth_linear_proxy_stack_bound {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (cols S : Finset P) (i : P)
    (z : P → ℝ) (G H K : ℝ) (hsym : s.g.IsSymm) (hG : 0 ≤ G)
    (hgamma : ∀ x ∈ S, ‖AndersonAC.S45.gamma t s x (z x)‖ ≤ G)
    (hrow : (∑ j, s.F t i j ^ 2) ≤ H)
    (hcube : (s.F t ^ 3) i i ≤ K) :
    (∑ x ∈ S,
      (fourthLinearEnvelope t s cols i x (z x)) ^ 2) ≤
      16 * G ^ 2 * H * K := by
  have hFsym : (s.F t).IsSymm := by
    apply Matrix.IsSymm.ext
    intro a b
    simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare,
      AndersonAC.S45.State.h, Matrix.IsSymm.apply hsym a b]
  have hFnonneg : ∀ a b, 0 ≤ s.F t a b := by
    intro a b
    simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare]
  have hroot : ∀ a b, Real.sqrt (s.F t a b) = ‖s.h t a b‖ := by
    intro a b
    simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare]
  let lin : P → ℝ := fun x =>
    4 * G * Real.sqrt (s.F t i x) *
      (∑ j, s.F t i j * Real.sqrt (s.F t i j * s.F t x j))
  have hlin_nonneg : ∀ x, 0 ≤ lin x := by
    intro x
    dsimp [lin]
    exact mul_nonneg
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hFnonneg i j) (Real.sqrt_nonneg _))
  have hEnvelope_le : ∀ x ∈ S, fourthLinearEnvelope t s cols i x (z x) ≤ lin x := by
    intro x hx
    unfold fourthLinearEnvelope
    let q : P → ℝ := fun j =>
      4 * G * Real.sqrt (s.F t i x) *
        (s.F t i j * Real.sqrt (s.F t i j * s.F t x j))
    have hterm : ∀ j,
        4 * ‖s.h t i j‖ ^ 3 *
            ‖AndersonAC.S45.gamma t s x (z x) * s.h t i x * s.h t x j‖ ≤ q j := by
      intro j
      have hg : ‖AndersonAC.S45.gamma t s x (z x) * s.h t i x * s.h t x j‖ ≤
          G * ‖s.h t i x‖ * ‖s.h t x j‖ := by
        rw [norm_mul, norm_mul]
        have := hgamma x hx
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right this (norm_nonneg _)) (norm_nonneg _)
      have hmulroot :
          Real.sqrt (s.F t i j * s.F t x j) =
            ‖s.h t i j‖ * ‖s.h t x j‖ := by
        rw [Real.sqrt_mul (hFnonneg i j), hroot, hroot]
      have hrooti := hroot i x
      have hrootj := hroot i j
      have hrootxj := hroot x j
      have hFij : s.F t i j = ‖s.h t i j‖ ^ 2 := by
        rfl
      have hcubeNorm : ‖s.h t i j‖ ^ 3 = s.F t i j * ‖s.h t i j‖ := by
        calc
          ‖s.h t i j‖ ^ 3 = ‖s.h t i j‖ ^ 2 * ‖s.h t i j‖ := by ring
          _ = s.F t i j * ‖s.h t i j‖ := by rw [← hFij]
      calc
        4 * ‖s.h t i j‖ ^ 3 *
            ‖AndersonAC.S45.gamma t s x (z x) * s.h t i x * s.h t x j‖ ≤
          4 * ‖s.h t i j‖ ^ 3 *
            (G * ‖s.h t i x‖ * ‖s.h t x j‖) := by
              gcongr
        _ = q j := by
          dsimp [q]
          calc
            4 * ‖s.h t i j‖ ^ 3 *
                (G * ‖s.h t i x‖ * ‖s.h t x j‖) =
              4 * G * Real.sqrt (s.F t i x) *
                (‖s.h t i j‖ ^ 3 * ‖s.h t x j‖) := by
                  rw [← hrooti]
                  ring
            _ = 4 * G * Real.sqrt (s.F t i x) *
                (s.F t i j * ‖s.h t i j‖ * ‖s.h t x j‖) := by
                  rw [hcubeNorm]
            _ = 4 * G * Real.sqrt (s.F t i x) *
                (s.F t i j * Real.sqrt (s.F t i j * s.F t x j)) := by
                  rw [hmulroot]
                  ring
    have hsumle :
        (∑ j ∈ cols.erase x,
          4 * ‖s.h t i j‖ ^ 3 *
            ‖AndersonAC.S45.gamma t s x (z x) * s.h t i x * s.h t x j‖) ≤
          ∑ j ∈ cols.erase x, q j := by
      apply Finset.sum_le_sum
      intro j hj
      exact hterm j
    have hqnonneg : ∀ j, 0 ≤ q j := by
      intro j
      dsimp [q]
      exact mul_nonneg
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        (mul_nonneg (hFnonneg i j) (Real.sqrt_nonneg _))
    have hsum_subset : (∑ j ∈ cols.erase x, q j) ≤ ∑ j, q j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (cols.erase x))
      intro j hj _
      exact hqnonneg j
    calc
      (∑ j ∈ cols.erase x,
        4 * ‖s.h t i j‖ ^ 3 *
          ‖AndersonAC.S45.gamma t s x (z x) * s.h t i x * s.h t x j‖)
          ≤ ∑ j ∈ cols.erase x, q j := hsumle
      _ ≤ ∑ j, q j := hsum_subset
      _ = lin x := by simp [q, lin, Finset.mul_sum]
  have hH : 0 ≤ H :=
    le_trans (Finset.sum_nonneg fun j _ => sq_nonneg (s.F t i j)) hrow
  have hlinStack : (∑ x ∈ S, lin x ^ 2) ≤ 16 * G ^ 2 * H * K :=
    fourth_linear_envelope_stack_bound
      (s.F t) hFsym hFnonneg i S G H K hH hrow hcube
  have hEnvelope_nonneg : ∀ x, 0 ≤ fourthLinearEnvelope t s cols i x (z x) := by
    intro x
    unfold fourthLinearEnvelope
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (norm_nonneg _)
  calc
    (∑ x ∈ S, (fourthLinearEnvelope t s cols i x (z x)) ^ 2) ≤
        ∑ x ∈ S, (lin x) ^ 2 := by
          apply Finset.sum_le_sum
          intro x hx
          exact (sq_le_sq₀ (hEnvelope_nonneg x) (hlin_nonneg x)).2 (hEnvelope_le x hx)
    _ ≤ 16 * G ^ 2 * H * K := hlinStack

/-- The quadratic term in the fourth-power expansion is smaller by one
additional row-cap factor. -/
theorem fourth_quadratic_envelope_stack_bound {P : Type*} [Fintype P]
    (F : Matrix P P ℝ) (i : P) (S : Finset P) (G H : ℝ)
    (hH : 0 ≤ H) (hrowsq : ∀ x, (∑ j, F x j ^ 2) ≤ H) :
    (∑ x ∈ S, (6 * G ^ 2 * F i x * (∑ j, F i j * F x j)) ^ 2) ≤
      36 * G ^ 4 * H ^ 3 := by
  classical
  let corr : P → ℝ := fun x => ∑ j, F i j * F x j
  have hrow_nonneg : ∀ x, 0 ≤ ∑ j, F x j ^ 2 := by
    intro x
    exact Finset.sum_nonneg fun j _ => sq_nonneg (F x j)
  have hcorr_sq : ∀ x, (corr x) ^ 2 ≤ H ^ 2 := by
    intro x
    have hcs : (corr x) ^ 2 ≤ (∑ j, F i j ^ 2) * ∑ j, F x j ^ 2 := by
      dsimp [corr]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hprod : (∑ j, F i j ^ 2) * (∑ j, F x j ^ 2) ≤ H * H := by
      calc
        (∑ j, F i j ^ 2) * (∑ j, F x j ^ 2) ≤
            H * (∑ j, F x j ^ 2) :=
              mul_le_mul_of_nonneg_right (hrowsq i) (hrow_nonneg x)
        _ ≤ H * H := mul_le_mul_of_nonneg_left (hrowsq x) hH
    have hHpow : H * H = H ^ 2 := by ring
    exact hcs.trans (hprod.trans_eq hHpow)
  have hsumSq : (∑ x, (F i x) ^ 2) ≤ H := hrowsq i
  calc
    (∑ x ∈ S, (6 * G ^ 2 * F i x * corr x) ^ 2) ≤
        ∑ x ∈ S, 36 * G ^ 4 * (F i x) ^ 2 * H ^ 2 := by
          apply Finset.sum_le_sum
          intro x hx
          have hcoef : 0 ≤ 36 * G ^ 4 * (F i x) ^ 2 := by positivity
          have hm := mul_le_mul_of_nonneg_left (hcorr_sq x) hcoef
          calc
            (6 * G ^ 2 * F i x * corr x) ^ 2 =
                (36 * G ^ 4 * (F i x) ^ 2) * corr x ^ 2 := by ring
            _ ≤ (36 * G ^ 4 * (F i x) ^ 2) * H ^ 2 := hm
    _ ≤ ∑ x, 36 * G ^ 4 * (F i x) ^ 2 * H ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          intro x hx _
          positivity
    _ = 36 * G ^ 4 * H ^ 2 * ∑ x, (F i x) ^ 2 := by
          calc
            _ = ∑ x, (36 * G ^ 4 * H ^ 2) * (F i x) ^ 2 := by
              apply Finset.sum_congr rfl
              intro x hx
              ring
            _ = 36 * G ^ 4 * H ^ 2 * ∑ x, (F i x) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 36 * G ^ 4 * H ^ 2 * H :=
          mul_le_mul_of_nonneg_left hsumSq (by positivity)
    _ = 36 * G ^ 4 * H ^ 3 := by ring

/-- The cubic envelope is controlled by the bounded row sums and the row
fourth-power cap. -/
theorem fourth_cubic_envelope_stack_bound {P : Type*} [Fintype P]
    (F : Matrix P P ℝ) (i : P) (S : Finset P) (G H A : ℝ)
    (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hrowsq : ∀ x, (∑ j, F x j ^ 2) ≤ H)
    (hrowsum : ∀ x, (∑ j, F x j) ≤ A)
    (hFnonneg : ∀ x j, 0 ≤ F x j) :
    (∑ x ∈ S,
      (4 * G ^ 3 * F i x * Real.sqrt (F i x) *
        (∑ j, Real.sqrt (F i j) * (F x j * Real.sqrt (F x j)))) ^ 2) ≤
      16 * G ^ 6 * A * H ^ 3 := by
  classical
  let cub x : ℝ := ∑ j, F x j ^ 3
  let third x : ℝ :=
    ∑ j, Real.sqrt (F i j) * (F x j * Real.sqrt (F x j))
  have hentrySq : ∀ x j, F x j ^ 2 ≤ H := by
    intro x j
    calc
      F x j ^ 2 ≤ ∑ k, F x k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (F x k)) (Finset.mem_univ j)
      _ ≤ H := hrowsq x
  have hentryRoot : ∀ x j, F x j ≤ Real.sqrt H := by
    intro x j
    exact Real.le_sqrt_of_sq_le (hentrySq x j)
  have hcub : ∀ x, cub x ≤ Real.sqrt H * H := by
    intro x
    dsimp [cub]
    calc
      ∑ j, F x j ^ 3 ≤ ∑ j, Real.sqrt H * F x j ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hmul := mul_le_mul_of_nonneg_right (hentryRoot x j)
          (sq_nonneg (F x j))
        nlinarith [hmul]
      _ = Real.sqrt H * ∑ j, F x j ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ Real.sqrt H * H := mul_le_mul_of_nonneg_left (hrowsq x)
        (Real.sqrt_nonneg H)
  have hthirdSq : ∀ x, third x ^ 2 ≤ A * (Real.sqrt H * H) := by
    intro x
    dsimp [third]
    have hcs :
        (∑ j, Real.sqrt (F i j) * (F x j * Real.sqrt (F x j))) ^ 2 ≤
          (∑ j, F i j) * cub x := by
      calc
        (∑ j, Real.sqrt (F i j) * (F x j * Real.sqrt (F x j))) ^ 2 ≤
            (∑ j, (Real.sqrt (F i j)) ^ 2) *
              ∑ j, (F x j * Real.sqrt (F x j)) ^ 2 :=
                Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ j, F i j) * cub x := by
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            rw [Real.sq_sqrt (hFnonneg i j)]
          · apply Finset.sum_congr rfl
            intro j hj
            rw [mul_pow, Real.sq_sqrt (hFnonneg x j)]
            ring
    have hrowSumNonneg : 0 ≤ ∑ j, F i j :=
      Finset.sum_nonneg fun j _ => hFnonneg i j
    have hcubNonneg : 0 ≤ cub x := by
      dsimp [cub]
      exact Finset.sum_nonneg fun j _ => pow_nonneg (hFnonneg x j) 3
    have hfirst := mul_le_mul_of_nonneg_right (hrowsum i) hcubNonneg
    have hsecond := mul_le_mul_of_nonneg_left (hcub x) hA
    exact hcs.trans (hfirst.trans hsecond)
  have hrowCube : cub i ≤ Real.sqrt H * H := hcub i
  calc
    (∑ x ∈ S,
      (4 * G ^ 3 * F i x * Real.sqrt (F i x) * third x) ^ 2) ≤
        ∑ x ∈ S, 16 * G ^ 6 * (F i x) ^ 3 *
          (A * (Real.sqrt H * H)) := by
            apply Finset.sum_le_sum
            intro x hx
            have hsqrt : (Real.sqrt (F i x)) ^ 2 = F i x :=
              Real.sq_sqrt (hFnonneg i x)
            have hcoef : 0 ≤ 16 * G ^ 6 * (F i x) ^ 3 :=
              mul_nonneg (by positivity) (pow_nonneg (hFnonneg i x) 3)
            have hm := mul_le_mul_of_nonneg_left (hthirdSq x) hcoef
            calc
              (4 * G ^ 3 * F i x * Real.sqrt (F i x) * third x) ^ 2 =
                  (16 * G ^ 6 * (F i x) ^ 3) * third x ^ 2 := by
                    calc
                      _ = (4 * G ^ 3) ^ 2 * (F i x) ^ 2 *
                          (Real.sqrt (F i x)) ^ 2 * third x ^ 2 := by ring
                      _ = (16 * G ^ 6 * (F i x) ^ 3) * third x ^ 2 := by
                        rw [hsqrt]
                        ring
              _ ≤ 16 * G ^ 6 * (F i x) ^ 3 *
                  (A * (Real.sqrt H * H)) := hm
    _ ≤ ∑ x, 16 * G ^ 6 * (F i x) ^ 3 *
          (A * (Real.sqrt H * H)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            intro x hx _
            exact mul_nonneg
              (mul_nonneg (by positivity) (pow_nonneg (hFnonneg i x) 3))
              (mul_nonneg hA (mul_nonneg (Real.sqrt_nonneg H) hH))
    _ = 16 * G ^ 6 * (A * (Real.sqrt H * H)) * cub i := by
          calc
            _ = ∑ x, (16 * G ^ 6 * (A * (Real.sqrt H * H))) * (F i x) ^ 3 := by
              apply Finset.sum_congr rfl
              intro x hx
              ring
            _ = 16 * G ^ 6 * (A * (Real.sqrt H * H)) * cub i := by
              simp [cub, Finset.mul_sum]
    _ ≤ 16 * G ^ 6 * (A * (Real.sqrt H * H)) * (Real.sqrt H * H) :=
          mul_le_mul_of_nonneg_left hrowCube (by positivity)
    _ = 16 * G ^ 6 * A * H ^ 3 := by
          have hrootSq : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH
          calc
            16 * G ^ 6 * (A * (Real.sqrt H * H)) * (Real.sqrt H * H) =
              16 * G ^ 6 * A * ((Real.sqrt H) ^ 2 * H ^ 2) := by ring
            _ = 16 * G ^ 6 * A * (H * H ^ 2) := by rw [hrootSq]
            _ = 16 * G ^ 6 * A * H ^ 3 := by ring

/-- The quartic remainder envelope is smaller still, using only the row
fourth-power cap. -/
theorem fourth_quartic_envelope_stack_bound {P : Type*} [Fintype P]
    (F : Matrix P P ℝ) (i : P) (S : Finset P) (G H : ℝ)
    (hH : 0 ≤ H) (hrowsq : ∀ x, (∑ j, F x j ^ 2) ≤ H) :
    (∑ x ∈ S,
      (G ^ 4 * (F i x) ^ 2 * (∑ j, F x j ^ 2)) ^ 2) ≤
      G ^ 8 * H ^ 4 := by
  classical
  have hrow_nonneg : ∀ x, 0 ≤ ∑ j, F x j ^ 2 := by
    intro x
    exact Finset.sum_nonneg fun j _ => sq_nonneg (F x j)
  have hentrySq : ∀ x, (F i x) ^ 2 ≤ H := by
    intro x
    calc
      (F i x) ^ 2 ≤ ∑ j, F i j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (F i j)) (Finset.mem_univ x)
      _ ≤ H := hrowsq i
  have hrowFourth : (∑ x, (F i x) ^ 4) ≤ H ^ 2 := by
    calc
      ∑ x, (F i x) ^ 4 ≤ ∑ x, H * (F i x) ^ 2 := by
        apply Finset.sum_le_sum
        intro x hx
        have hm := mul_le_mul_of_nonneg_right (hentrySq x) (sq_nonneg (F i x))
        nlinarith [hm]
      _ = H * ∑ x, (F i x) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ H * H := mul_le_mul_of_nonneg_left (hrowsq i) hH
      _ = H ^ 2 := by ring
  calc
    (∑ x ∈ S,
      (G ^ 4 * (F i x) ^ 2 * (∑ j, F x j ^ 2)) ^ 2) ≤
        ∑ x ∈ S, G ^ 8 * (F i x) ^ 4 * H ^ 2 := by
          apply Finset.sum_le_sum
          intro x hx
          have hsquare : (∑ j, F x j ^ 2) ^ 2 ≤ H ^ 2 :=
            (sq_le_sq₀ (hrow_nonneg x) hH).2 (hrowsq x)
          have hcoef : 0 ≤ G ^ 8 * (F i x) ^ 4 := by positivity
          have hm := mul_le_mul_of_nonneg_left hsquare hcoef
          calc
            (G ^ 4 * (F i x) ^ 2 * (∑ j, F x j ^ 2)) ^ 2 =
                (G ^ 8 * (F i x) ^ 4) * (∑ j, F x j ^ 2) ^ 2 := by ring
            _ ≤ G ^ 8 * (F i x) ^ 4 * H ^ 2 := hm
    _ ≤ ∑ x, G ^ 8 * (F i x) ^ 4 * H ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          intro x hx _
          positivity
    _ = G ^ 8 * H ^ 2 * ∑ x, (F i x) ^ 4 := by
          calc
            _ = ∑ x, (G ^ 8 * H ^ 2) * (F i x) ^ 4 := by
              apply Finset.sum_congr rfl
              intro x hx
              ring
            _ = G ^ 8 * H ^ 2 * ∑ x, (F i x) ^ 4 := by rw [Finset.mul_sum]
    _ ≤ G ^ 8 * H ^ 2 * H ^ 2 :=
          mul_le_mul_of_nonneg_left hrowFourth (by positivity)
    _ = G ^ 8 * H ^ 4 := by ring

end AndersonAC.AgentS45
