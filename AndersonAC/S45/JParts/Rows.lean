module

public import AndersonAC.S45.JParts.Envelopes

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

/-- Combining the four scalar expansion envelopes costs only a factor four in
the sum of their separate square-stack bounds. -/
theorem fourth_all_envelopes_stack_bound {P : Type*} [Fintype P] [DecidableEq P]
    (F : Matrix P P ℝ) (hFsym : F.IsSymm) (hFnonneg : ∀ x j, 0 ≤ F x j)
    (i : P) (S : Finset P) (G H A K : ℝ) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hrowsq : ∀ x, (∑ j, F x j ^ 2) ≤ H)
    (hrowsum : ∀ x, (∑ j, F x j) ≤ A)
    (hcube : (F ^ 3) i i ≤ K) :
    (∑ x ∈ S,
      (4 * G * Real.sqrt (F i x) *
          (∑ j, F i j * Real.sqrt (F i j * F x j)) +
        6 * G ^ 2 * F i x * (∑ j, F i j * F x j) +
        4 * G ^ 3 * F i x * Real.sqrt (F i x) *
          (∑ j, Real.sqrt (F i j) * (F x j * Real.sqrt (F x j))) +
        G ^ 4 * (F i x) ^ 2 * (∑ j, F x j ^ 2)) ^ 2) ≤
      4 * (16 * G ^ 2 * H * K + 36 * G ^ 4 * H ^ 3 +
        16 * G ^ 6 * A * H ^ 3 + G ^ 8 * H ^ 4) := by
  let lin : P → ℝ := fun x => 4 * G * Real.sqrt (F i x) *
    (∑ j, F i j * Real.sqrt (F i j * F x j))
  let quad : P → ℝ := fun x => 6 * G ^ 2 * F i x * (∑ j, F i j * F x j)
  let cubic : P → ℝ := fun x => 4 * G ^ 3 * F i x * Real.sqrt (F i x) *
    (∑ j, Real.sqrt (F i j) * (F x j * Real.sqrt (F x j)))
  let quartic : P → ℝ := fun x => G ^ 4 * (F i x) ^ 2 * (∑ j, F x j ^ 2)
  have hlin := fourth_linear_envelope_stack_bound F hFsym hFnonneg i S G H K hH
    (hrowsq i) hcube
  have hquad := fourth_quadratic_envelope_stack_bound F i S G H hH hrowsq
  have hcubic := fourth_cubic_envelope_stack_bound F i S G H A hH hA
    hrowsq hrowsum hFnonneg
  have hquartic := fourth_quartic_envelope_stack_bound F i S G H hH hrowsq
  have hfour (x : P) :
      (lin x + quad x + cubic x + quartic x) ^ 2 ≤
        4 * (lin x ^ 2 + quad x ^ 2 + cubic x ^ 2 + quartic x ^ 2) := by
    nlinarith [sq_nonneg (lin x - quad x), sq_nonneg (lin x - cubic x),
      sq_nonneg (lin x - quartic x), sq_nonneg (quad x - cubic x),
      sq_nonneg (quad x - quartic x), sq_nonneg (cubic x - quartic x)]
  calc
    (∑ x ∈ S, (lin x + quad x + cubic x + quartic x) ^ 2) ≤
        ∑ x ∈ S, 4 * (lin x ^ 2 + quad x ^ 2 + cubic x ^ 2 + quartic x ^ 2) := by
          apply Finset.sum_le_sum
          intro x hx
          exact hfour x
    _ = 4 * ((∑ x ∈ S, lin x ^ 2) + (∑ x ∈ S, quad x ^ 2) +
        (∑ x ∈ S, cubic x ^ 2) + (∑ x ∈ S, quartic x ^ 2)) := by
          calc
            _ = 4 * ∑ x ∈ S,
                (lin x ^ 2 + quad x ^ 2 + cubic x ^ 2 + quartic x ^ 2) := by
                  rw [← Finset.mul_sum]
            _ = 4 * ((∑ x ∈ S, lin x ^ 2) + (∑ x ∈ S, quad x ^ 2) +
                (∑ x ∈ S, cubic x ^ 2) + (∑ x ∈ S, quartic x ^ 2)) := by
                  simp_rw [Finset.sum_add_distrib]
    _ ≤ 4 * (16 * G ^ 2 * H * K + 36 * G ^ 4 * H ^ 3 +
        16 * G ^ 6 * A * H ^ 3 + G ^ 8 * H ^ 4) := by
          gcongr

/-- Pointwise fourth-proxy increments are bounded by the four matrix
envelopes used in `fourth_all_envelopes_stack_bound`. -/
theorem fourthProxy_abs_le_F_envelopes {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (cols : Finset P)
    (i x : P) (ξ G : ℝ) (hG : 0 ≤ G)
    (hgamma : ‖AndersonAC.S45.gamma t s x ξ‖ ≤ G) :
    |AndersonAC.S45.fourthProxy t s cols i x ξ| ≤
      4 * G * Real.sqrt (s.F t i x) *
          (∑ j, s.F t i j * Real.sqrt (s.F t i j * s.F t x j)) +
      6 * G ^ 2 * s.F t i x * (∑ j, s.F t i j * s.F t x j) +
      4 * G ^ 3 * s.F t i x * Real.sqrt (s.F t i x) *
          (∑ j, Real.sqrt (s.F t i j) * (s.F t x j * Real.sqrt (s.F t x j))) +
      G ^ 4 * (s.F t i x) ^ 2 * (∑ j, s.F t x j ^ 2) := by
  have hFnonneg : ∀ a b, 0 ≤ s.F t a b := by
    intro a b
    simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare]
  have hroot : ∀ a b, Real.sqrt (s.F t a b) = ‖s.h t a b‖ := by
    intro a b
    simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare]
  have hprod : ∀ j,
      ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ≤
        G * ‖s.h t i x‖ * ‖s.h t x j‖ := by
    intro j
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hgamma (norm_nonneg _)) (norm_nonneg _)
  let e₁ : P → ℝ := fun j =>
    4 * ‖s.h t i j‖ ^ 3 *
      ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖
  let e₂ : P → ℝ := fun j =>
    6 * ‖s.h t i j‖ ^ 2 *
      ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 2
  let e₃ : P → ℝ := fun j =>
    4 * ‖s.h t i j‖ *
      ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 3
  let e₄ : P → ℝ := fun j =>
      ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 4
  let u₁ : P → ℝ := fun j =>
    4 * G * Real.sqrt (s.F t i x) *
      (s.F t i j * Real.sqrt (s.F t i j * s.F t x j))
  let u₂ : P → ℝ := fun j =>
    6 * G ^ 2 * s.F t i x * (s.F t i j * s.F t x j)
  let u₃ : P → ℝ := fun j =>
    4 * G ^ 3 * s.F t i x * Real.sqrt (s.F t i x) *
      (Real.sqrt (s.F t i j) * (s.F t x j * Real.sqrt (s.F t x j)))
  let u₄ : P → ℝ := fun j => G ^ 4 * (s.F t i x) ^ 2 * (s.F t x j) ^ 2
  have hFij : ∀ a b, s.F t a b = ‖s.h t a b‖ ^ 2 := by
    intro a b
    rfl
  have hcubeNorm : ∀ a b, ‖s.h t a b‖ ^ 3 = s.F t a b * ‖s.h t a b‖ := by
    intro a b
    calc
      ‖s.h t a b‖ ^ 3 = ‖s.h t a b‖ ^ 2 * ‖s.h t a b‖ := by ring
      _ = s.F t a b * ‖s.h t a b‖ := by rw [← hFij a b]
  have hterm₁ : ∀ j, e₁ j ≤ u₁ j := by
    intro j
    dsimp [e₁, u₁]
    have hmulroot :
        Real.sqrt (s.F t i j * s.F t x j) = ‖s.h t i j‖ * ‖s.h t x j‖ := by
      rw [Real.sqrt_mul (hFnonneg i j), hroot, hroot]
    calc
      4 * ‖s.h t i j‖ ^ 3 *
          ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ≤
        4 * ‖s.h t i j‖ ^ 3 * (G * ‖s.h t i x‖ * ‖s.h t x j‖) := by
          exact mul_le_mul_of_nonneg_left (hprod j) (by positivity)
      _ = 4 * G * ‖s.h t i x‖ *
          (‖s.h t i j‖ ^ 3 * ‖s.h t x j‖) := by ring
      _ = 4 * G * Real.sqrt (s.F t i x) *
          (‖s.h t i j‖ ^ 3 * ‖s.h t x j‖) := by rw [← hroot i x]
      _ = 4 * G * Real.sqrt (s.F t i x) *
          (s.F t i j * ‖s.h t i j‖ * ‖s.h t x j‖) := by rw [hcubeNorm i j]
      _ = 4 * G * Real.sqrt (s.F t i x) *
          (s.F t i j * Real.sqrt (s.F t i j * s.F t x j)) := by
            rw [hmulroot]
            ring
  have hterm₂ : ∀ j, e₂ j ≤ u₂ j := by
    intro j
    dsimp [e₂, u₂]
    have hpow :
        ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 2 ≤
          (G * ‖s.h t i x‖ * ‖s.h t x j‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hprod j)
    calc
      6 * ‖s.h t i j‖ ^ 2 *
          ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 2 ≤
        6 * ‖s.h t i j‖ ^ 2 *
          (G * ‖s.h t i x‖ * ‖s.h t x j‖) ^ 2 := by gcongr
      _ = 6 * G ^ 2 * s.F t i x * (s.F t i j * s.F t x j) := by
          calc
            _ = 6 * G ^ 2 * (‖s.h t i x‖ ^ 2) *
                ((‖s.h t i j‖ ^ 2) * (‖s.h t x j‖ ^ 2)) := by ring
            _ = 6 * G ^ 2 * s.F t i x * (s.F t i j * s.F t x j) := by
                rw [← hFij i x, ← hFij i j, ← hFij x j]
  have hterm₃ : ∀ j, e₃ j ≤ u₃ j := by
    intro j
    dsimp [e₃, u₃]
    have hpow :
        ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 3 ≤
          (G * ‖s.h t i x‖ * ‖s.h t x j‖) ^ 3 := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (hprod j) 3)
    calc
      4 * ‖s.h t i j‖ *
          ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 3 ≤
        4 * ‖s.h t i j‖ *
          (G * ‖s.h t i x‖ * ‖s.h t x j‖) ^ 3 := by gcongr
      _ = 4 * G ^ 3 * ‖s.h t i x‖ ^ 3 * ‖s.h t i j‖ * ‖s.h t x j‖ ^ 3 := by ring
      _ = 4 * G ^ 3 * s.F t i x * Real.sqrt (s.F t i x) *
          (Real.sqrt (s.F t i j) * (s.F t x j * Real.sqrt (s.F t x j))) := by
          rw [hcubeNorm i x, hcubeNorm x j, ← hroot i x, ← hroot i j,
            ← hroot x j]
          ring
  have hterm₄ : ∀ j, e₄ j ≤ u₄ j := by
    intro j
    dsimp [e₄, u₄]
    have hpow :
        ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 4 ≤
          (G * ‖s.h t i x‖ * ‖s.h t x j‖) ^ 4 := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (hprod j) 4)
    calc
      ‖AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t x j‖ ^ 4 ≤
          (G * ‖s.h t i x‖ * ‖s.h t x j‖) ^ 4 := hpow
      _ = G ^ 4 * (s.F t i x) ^ 2 * (s.F t x j) ^ 2 := by
          calc
            _ = G ^ 4 * (‖s.h t i x‖ ^ 2) ^ 2 * (‖s.h t x j‖ ^ 2) ^ 2 := by ring
            _ = G ^ 4 * (s.F t i x) ^ 2 * (s.F t x j) ^ 2 := by
              rw [← hFij i x, ← hFij x j]
  have hsumBase :
      |AndersonAC.S45.fourthProxy t s cols i x ξ| ≤
        (∑ j ∈ cols.erase x, e₁ j) + (∑ j ∈ cols.erase x, e₂ j) +
          (∑ j ∈ cols.erase x, e₃ j) + (∑ j ∈ cols.erase x, e₄ j) := by
    by_cases hix : i = x
    · subst x
      simp [AndersonAC.S45.fourthProxy]
      positivity
    · have hbase := fourthProxy_abs_le t s cols i x ξ hix
      simpa [e₁, e₂, e₃, e₄, Finset.sum_add_distrib] using hbase
  have hE₁ : ∑ j ∈ cols.erase x, e₁ j ≤ ∑ j, u₁ j := by
    calc
      ∑ j ∈ cols.erase x, e₁ j ≤ ∑ j ∈ cols.erase x, u₁ j :=
        Finset.sum_le_sum fun j _ => hterm₁ j
      _ ≤ ∑ j, u₁ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (cols.erase x))
        intro j hj _
        dsimp [u₁]
        exact mul_nonneg
          (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
          (mul_nonneg (hFnonneg i j) (Real.sqrt_nonneg _))
  have hE₂ : ∑ j ∈ cols.erase x, e₂ j ≤ ∑ j, u₂ j := by
    calc
      ∑ j ∈ cols.erase x, e₂ j ≤ ∑ j ∈ cols.erase x, u₂ j :=
        Finset.sum_le_sum fun j _ => hterm₂ j
      _ ≤ ∑ j, u₂ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (cols.erase x))
        intro j hj _
        dsimp [u₂]
        exact mul_nonneg
          (mul_nonneg (by positivity) (hFnonneg i x))
          (mul_nonneg (hFnonneg i j) (hFnonneg x j))
  have hE₃ : ∑ j ∈ cols.erase x, e₃ j ≤ ∑ j, u₃ j := by
    calc
      ∑ j ∈ cols.erase x, e₃ j ≤ ∑ j ∈ cols.erase x, u₃ j :=
        Finset.sum_le_sum fun j _ => hterm₃ j
      _ ≤ ∑ j, u₃ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (cols.erase x))
        intro j hj _
        dsimp [u₃]
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (by positivity) (hFnonneg i x))
            (Real.sqrt_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (hFnonneg x j) (Real.sqrt_nonneg _)))
  have hE₄ : ∑ j ∈ cols.erase x, e₄ j ≤ ∑ j, u₄ j := by
    calc
      ∑ j ∈ cols.erase x, e₄ j ≤ ∑ j ∈ cols.erase x, u₄ j :=
        Finset.sum_le_sum fun j _ => hterm₄ j
      _ ≤ ∑ j, u₄ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (cols.erase x))
        intro j hj _
        dsimp [u₄]
        exact mul_nonneg
          (mul_nonneg (by positivity) (sq_nonneg (s.F t i x)))
          (sq_nonneg (s.F t x j))
  calc
    |AndersonAC.S45.fourthProxy t s cols i x ξ| ≤
        (∑ j ∈ cols.erase x, e₁ j) + (∑ j ∈ cols.erase x, e₂ j) +
          (∑ j ∈ cols.erase x, e₃ j) + (∑ j ∈ cols.erase x, e₄ j) := hsumBase
    _ ≤ (∑ j, u₁ j) + (∑ j, u₂ j) + (∑ j, u₃ j) + (∑ j, u₄ j) := by
          linarith
    _ = 4 * G * Real.sqrt (s.F t i x) *
          (∑ j, s.F t i j * Real.sqrt (s.F t i j * s.F t x j)) +
        6 * G ^ 2 * s.F t i x * (∑ j, s.F t i j * s.F t x j) +
        4 * G ^ 3 * s.F t i x * Real.sqrt (s.F t i x) *
          (∑ j, Real.sqrt (s.F t i j) * (s.F t x j * Real.sqrt (s.F t x j))) +
        G ^ 4 * (s.F t i x) ^ 2 * (∑ j, s.F t x j ^ 2) := by
          simp [u₁, u₂, u₃, u₄, Finset.mul_sum]

/-- The deterministic square-stack estimate follows from row data and a
uniform pointwise bound on the scalar pivot parameter. -/
theorem fourthProxy_square_stack_of_matrix_bounds {P : Type*} [Fintype P]
    [DecidableEq P] (t : ℝ) (s : AndersonAC.S45.State P)
    (cols S : Finset P) (i : P) (z : P → ℝ) (G H A K : ℝ)
    (hG : 0 ≤ G) (hsym : s.g.IsSymm)
    (hgamma : ∀ x ∈ S, ‖AndersonAC.S45.gamma t s x (z x)‖ ≤ G)
    (hrowsq : ∀ r, (∑ j, s.F t r j ^ 2) ≤ H)
    (hrowsum : ∀ r, (∑ j, s.F t r j) ≤ A)
    (hcube : (s.F t ^ 3) i i ≤ K) :
    (∑ x ∈ S,
      |AndersonAC.S45.fourthProxy t s cols i x (z x)| ^ 2) ≤
      4 * (16 * G ^ 2 * H * K + 36 * G ^ 4 * H ^ 3 +
        16 * G ^ 6 * A * H ^ 3 + G ^ 8 * H ^ 4) := by
  have hFsym : (s.F t).IsSymm := by
    apply Matrix.IsSymm.ext
    intro a b
    simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare,
      AndersonAC.S45.State.h, Matrix.IsSymm.apply hsym a b]
  have hFnonneg : ∀ a b, 0 ≤ s.F t a b := by
    intro a b
    simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare]
  have hpoint : ∀ x ∈ S,
      |AndersonAC.S45.fourthProxy t s cols i x (z x)| ^ 2 ≤
        (4 * G * Real.sqrt (s.F t i x) *
            (∑ j, s.F t i j * Real.sqrt (s.F t i j * s.F t x j)) +
          6 * G ^ 2 * s.F t i x * (∑ j, s.F t i j * s.F t x j) +
          4 * G ^ 3 * s.F t i x * Real.sqrt (s.F t i x) *
            (∑ j, Real.sqrt (s.F t i j) *
              (s.F t x j * Real.sqrt (s.F t x j))) +
          G ^ 4 * (s.F t i x) ^ 2 * (∑ j, s.F t x j ^ 2)) ^ 2 := by
    intro x hx
    have hp := fourthProxy_abs_le_F_envelopes t s cols i x (z x) G hG
      (hgamma x hx)
    have hnonneg : 0 ≤
        4 * G * Real.sqrt (s.F t i x) *
            (∑ j, s.F t i j * Real.sqrt (s.F t i j * s.F t x j)) +
          6 * G ^ 2 * s.F t i x * (∑ j, s.F t i j * s.F t x j) +
          4 * G ^ 3 * s.F t i x * Real.sqrt (s.F t i x) *
            (∑ j, Real.sqrt (s.F t i j) *
              (s.F t x j * Real.sqrt (s.F t x j))) +
          G ^ 4 * (s.F t i x) ^ 2 * (∑ j, s.F t x j ^ 2) := by
      have h1 : 0 ≤ 4 * G * Real.sqrt (s.F t i x) *
          (∑ j, s.F t i j * Real.sqrt (s.F t i j * s.F t x j)) :=
        mul_nonneg
          (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
          (Finset.sum_nonneg fun j _ =>
            mul_nonneg (hFnonneg i j) (Real.sqrt_nonneg _))
      have h2 : 0 ≤ 6 * G ^ 2 * s.F t i x *
          (∑ j, s.F t i j * s.F t x j) :=
        mul_nonneg
          (mul_nonneg (by positivity) (hFnonneg i x))
          (Finset.sum_nonneg fun j _ => mul_nonneg (hFnonneg i j) (hFnonneg x j))
      have h3 : 0 ≤ 4 * G ^ 3 * s.F t i x * Real.sqrt (s.F t i x) *
          (∑ j, Real.sqrt (s.F t i j) * (s.F t x j * Real.sqrt (s.F t x j))) := by
        have hcoeff : 0 ≤ 4 * G ^ 3 * s.F t i x * Real.sqrt (s.F t i x) :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hG 3))
              (hFnonneg i x))
            (Real.sqrt_nonneg _)
        have hsum : 0 ≤ ∑ j, Real.sqrt (s.F t i j) *
            (s.F t x j * Real.sqrt (s.F t x j)) :=
          Finset.sum_nonneg fun j _ =>
            mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hFnonneg x j)
              (Real.sqrt_nonneg _))
        exact mul_nonneg hcoeff hsum
      have h4 : 0 ≤ G ^ 4 * (s.F t i x) ^ 2 *
          (∑ j, s.F t x j ^ 2) :=
        mul_nonneg
          (mul_nonneg (pow_nonneg hG 4) (sq_nonneg (s.F t i x)))
          (Finset.sum_nonneg fun j _ => sq_nonneg (s.F t x j))
      linarith
    exact (sq_le_sq₀ (abs_nonneg _) hnonneg).2 hp
  calc
    (∑ x ∈ S,
      |AndersonAC.S45.fourthProxy t s cols i x (z x)| ^ 2) ≤
        ∑ x ∈ S,
          (4 * G * Real.sqrt (s.F t i x) *
              (∑ j, s.F t i j * Real.sqrt (s.F t i j * s.F t x j)) +
            6 * G ^ 2 * s.F t i x * (∑ j, s.F t i j * s.F t x j) +
            4 * G ^ 3 * s.F t i x * Real.sqrt (s.F t i x) *
              (∑ j, Real.sqrt (s.F t i j) *
                (s.F t x j * Real.sqrt (s.F t x j))) +
            G ^ 4 * (s.F t i x) ^ 2 * (∑ j, s.F t x j ^ 2)) ^ 2 := by
              apply Finset.sum_le_sum
              intro x hx
              exact hpoint x hx
    _ ≤ 4 * (16 * G ^ 2 * H * K + 36 * G ^ 4 * H ^ 3 +
          16 * G ^ 6 * A * H ^ 3 + G ^ 8 * H ^ 4) :=
            fourth_all_envelopes_stack_bound
              (s.F t) hFsym hFnonneg i S G H A K
              (le_trans (Finset.sum_nonneg fun j _ => sq_nonneg (s.F t i j))
                (hrowsq i))
              (le_trans (Finset.sum_nonneg fun j _ => hFnonneg i j) (hrowsum i))
              hrowsq hrowsum hcube

end AndersonAC.AgentS45
