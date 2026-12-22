module

public import AndersonAC.S45.JParts.FourthMean

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

open AndersonAC.S45

def Jmodel {P : Type*} [DecidableEq P] (h : CMat P) (x : P) (a b : ℂ) : CMat P :=
  fun i j => if i = x ∨ j = x then 0 else
    a * h i x * h i j * h x j + b * h i x ^ 2 * h x j ^ 2

theorem Jinc_eq_model {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : State P) (x : P) (ξ : ℝ) :
    Jinc t s x ξ = Jmodel (s.h t) x (-2 * gamma t s x ξ)
      (gamma t s x ξ ^ 2 - (1 - s.K t x x)⁻¹) := by
  ext i j
  by_cases hi : i = x <;> by_cases hj : j = x
  · simp [Jinc, Jmodel, pad, survivors, hi]
  · simp [Jinc, Jmodel, pad, survivors, hi]
  · simp [Jinc, Jmodel, pad, survivors, hj]
  · simp [Jinc, Jmodel, pad, survivors, hi, hj, AndersonAC.S45.State.K,
      AndersonAC.S45.entrywiseSquare, AndersonAC.Blueprint.entrywiseSquare]

theorem Jmodel_decompose {P : Type*} [DecidableEq P]
    (h : CMat P) (x : P) (a b : ℂ) :
    Jmodel h x a b = a • Jmodel h x 1 0 + b • Jmodel h x 0 1 := by
  ext i j
  simp only [Jmodel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem Jmodel_apply_symm {P : Type*} [DecidableEq P]
    (h : CMat P) (x : P) (a b : ℂ) (hh : ∀ i j, h j i = h i j) (i j : P) :
    (Jmodel h x a b) j i = (Jmodel h x a b) i j := by
  dsimp only [Jmodel]
  by_cases hi : i = x <;> by_cases hj : j = x
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, or_false, false_or, if_false]
    rw [hh j i, hh j x, hh x i]
    ring

theorem Jmodel_symm {P : Type*} [DecidableEq P]
    (h : CMat P) (x : P) (a b : ℂ) (hh : h.IsSymm) :
    (Jmodel h x a b).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  exact Jmodel_apply_symm h x a b (fun p q => hh.apply p q) i j

theorem complex_norm_add_sq_le (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have ht := (sq_le_sq₀ (norm_nonneg (a + b)) (by positivity : 0 ≤ ‖a‖ + ‖b‖)).2
    (norm_add_le a b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem complex_norm_sub_sq_le (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using complex_norm_add_sq_le a (-b)

theorem matrix_norm_le_of_l2sq_bound {P : Type*} [Fintype P] [DecidableEq P]
    (A : CMat P) (R : ℝ) (hR : 0 ≤ R)
    (hvec : ∀ u, l2sq (A *ᵥ u) ≤ R ^ 2 * l2sq u) : ‖A‖ ≤ R := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro u
  rw [← WithLp.toLp_ofLp (p := 2) u, Matrix.toEuclideanCLM_toLp]
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  calc
    _ ≤ Real.sqrt (R ^ 2 * l2sq (WithLp.ofLp u)) := Real.sqrt_le_sqrt (hvec _)
    _ = R * Real.sqrt (l2sq (WithLp.ofLp u)) := by
      rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]

theorem matrix_symmetric_row_bound {P : Type*} [Fintype P] [DecidableEq P]
    (A : CMat P) (R : ℝ) (hR : 0 ≤ R)
    (hsym : ∀ i j, ‖A i j‖ = ‖A j i‖) (hrow : ∀ i, (∑ j, ‖A i j‖) ≤ R) :
    ‖A‖ ≤ R := by
  apply matrix_norm_le_of_l2sq_bound A R hR
  intro u
  have hcell : ∀ i, ‖(A *ᵥ u) i‖ ^ 2 ≤ R * ∑ j, ‖A i j‖ * ‖u j‖ ^ 2 := by
    intro i
    have htri : ‖(A *ᵥ u) i‖ ≤ ∑ j, ‖A i j‖ * ‖u j‖ := by
      simpa only [Matrix.mulVec, dotProduct, norm_mul] using
        norm_sum_le Finset.univ (fun j => A i j * u j)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun j => ‖A i j‖ * ‖u j‖) (f := fun j => ‖A i j‖)
      (g := fun j => ‖A i j‖ * ‖u j‖ ^ 2)
      (fun j _ => norm_nonneg _) (fun j _ => by positivity)
      (fun j _ => by nlinarith)
    calc
      _ ≤ (∑ j, ‖A i j‖ * ‖u j‖) ^ 2 := by gcongr
      _ ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖u j‖ ^ 2 := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ => by positivity)
  calc
    _ ≤ ∑ i, R * ∑ j, ‖A i j‖ * ‖u j‖ ^ 2 := Finset.sum_le_sum fun i _ => hcell i
    _ = R * ∑ j, ‖u j‖ ^ 2 * ∑ i, ‖A j i‖ := by
      rw [← Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hsym i j]
      ring
    _ ≤ R * ∑ j, ‖u j‖ ^ 2 * R := by
      apply mul_le_mul_of_nonneg_left _ hR
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hrow j) (sq_nonneg _)
    _ = R ^ 2 * l2sq u := by simp [l2sq, Finset.mul_sum]; ring

/-- The scaled Green matrix is symmetric when the unscaled one is. -/
theorem State_h_symm {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (hsym : s.g.IsSymm) (p q : P) :
    s.h t q p = s.h t p q := by
  have hgpq : s.g q p = s.g p q := hsym.apply p q
  simp only [State.h, Matrix.smul_apply, smul_eq_mul, hgpq]

/-- The entrywise square is symmetric under the same hypothesis. -/
theorem State_K_symm {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (hsym : s.g.IsSymm) (p q : P) :
    s.K t q p = s.K t p q := by
  simp only [State.K, AndersonAC.S45.entrywiseSquare,
    AndersonAC.Blueprint.entrywiseSquare]
  rw [State_h_symm s t hsym p q]

/-- Norms of the entrywise square are the `F` weights. -/
theorem State_K_norm {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (i j : P) : ‖s.K t i j‖ = s.F t i j := by
  simp only [State.K, AndersonAC.S45.entrywiseSquare,
    AndersonAC.Blueprint.entrywiseSquare, State.F, entryAbsSquare, norm_pow]

/-- Row sums of the restored linear mean matrix, via the contraction bounds. -/
theorem Jlin_restored_rowsum {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (μ : P → ℂ) (S : Finset P) (m A : ℝ)
    (hsym : s.g.IsSymm) (hm : 0 ≤ m) (hA : 0 ≤ A)
    (hrow : ∀ r, (∑ j, s.F t r j) ≤ A)
    (hμ : ∀ x ∈ S, ‖μ x‖ ≤ m) (i : P) :
    (∑ j, ‖∑ x ∈ S, μ x * s.h t i x * s.h t i j * s.h t x j‖) ≤
      A * m * ‖s.h t‖ := by
  classical
  let μ' : P → ℂ := fun x => if x ∈ S then μ x else 0
  have hμ' : ∀ x, ‖μ' x‖ ≤ m := by
    intro x
    dsimp only [μ']
    split_ifs with hx
    · exact hμ x hx
    · simpa only [norm_zero] using hm
  obtain ⟨hmax, hl2⟩ :=
    mean_contraction_row_bounds s t μ' i A m hsym hA hm hrow hμ'
  have hsplit : ∀ j, (∑ x, μ' x * s.h t i x * s.h t x j)
      = ∑ x ∈ S, μ x * s.h t i x * s.h t x j := by
    intro j
    simp only [μ', ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have heq : ∀ j, (∑ x ∈ S, μ x * s.h t i x * s.h t i j * s.h t x j)
      = s.h t i j * (∑ x, μ' x * s.h t i x * s.h t x j) := by
    intro j
    rw [hsplit j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hl2nn : 0 ≤ l2sq (fun j => ∑ x, μ' x * s.h t i x * s.h t x j) := by
    unfold l2sq
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcs : (∑ j, ‖s.h t i j‖ * ‖∑ x, μ' x * s.h t i x * s.h t x j‖) ^ 2 ≤
      (A * m * ‖s.h t‖) ^ 2 := by
    calc
      _ ≤ (∑ j, ‖s.h t i j‖ ^ 2) *
          (∑ j, ‖∑ x, μ' x * s.h t i x * s.h t x j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j, s.F t i j) *
          l2sq (fun j => ∑ x, μ' x * s.h t i x * s.h t x j) := by
        simp only [l2sq, State.F, entryAbsSquare]
      _ ≤ A * (‖s.h t‖ ^ 2 * m ^ 2 * A) :=
        mul_le_mul (hrow i) hl2 hl2nn hA
      _ = (A * m * ‖s.h t‖) ^ 2 := by ring
  have hsum : (∑ j, ‖∑ x ∈ S, μ x * s.h t i x * s.h t i j * s.h t x j‖)
      = ∑ j, ‖s.h t i j‖ * ‖∑ x, μ' x * s.h t i x * s.h t x j‖ := by
    apply Finset.sum_congr rfl
    intro j _
    rw [heq j, norm_mul]
  rw [hsum]
  exact (sq_le_sq₀ (Finset.sum_nonneg fun j _ => by positivity)
    (mul_nonneg (mul_nonneg hA hm) (norm_nonneg _))).1 hcs

/-- Restored linear mean matrix (pivot zeroing removed). -/
def JlinRestored {P : Type*} [Fintype P] [DecidableEq P]
    (h : CMat P) (μ : P → ℂ) (S : Finset P) : CMat P :=
  fun i j => ∑ x ∈ S, μ x * h i x * h i j * h x j

/-- Pivot-restoration correction for the linear mean. -/
def JlinCorrection {P : Type*} [Fintype P] [DecidableEq P]
    (h : CMat P) (μ : P → ℂ) : CMat P :=
  fun i j => μ i * h i i * h i j ^ 2 +
    (if j = i then 0 else μ j * h i j ^ 2 * h j j)

/-- Restored quadratic mean matrix. -/
def JquadRestored {P : Type*} [Fintype P] [DecidableEq P]
    (K : CMat P) (c : P → ℂ) (S : Finset P) : CMat P :=
  fun i j => ∑ x ∈ S, c x * K i x * K x j

/-- Pivot-restoration correction for the quadratic mean. -/
def JquadCorrection {P : Type*} [Fintype P] [DecidableEq P]
    (K : CMat P) (c : P → ℂ) : CMat P :=
  fun i j => c i * K i i * K i j +
    (if j = i then 0 else c j * K i j * K j j)

/-- Nonnegativity of the `F` weights. -/
theorem State_F_nonneg {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (a b : P) : 0 ≤ s.F t a b := by
  simp only [State.F, entryAbsSquare]
  positivity

/-- Operator norm of the restored linear mean matrix. -/
theorem Jlin_restored_norm {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (μ : P → ℂ) (S : Finset P) (m A : ℝ)
    (hsym : s.g.IsSymm) (hm : 0 ≤ m) (hA : 0 ≤ A)
    (hrow : ∀ r, (∑ j, s.F t r j) ≤ A)
    (hμ : ∀ x ∈ S, ‖μ x‖ ≤ m) :
    ‖JlinRestored (s.h t) μ S‖ ≤ A * m * ‖s.h t‖ := by
  apply matrix_symmetric_row_bound _ _
    (mul_nonneg (mul_nonneg hA hm) (norm_nonneg _))
  · intro i j
    simp only [JlinRestored]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    simp only [State_h_symm s t hsym x j, State_h_symm s t hsym i j,
      State_h_symm s t hsym i x]
    ring
  · intro i
    simp only [JlinRestored]
    exact Jlin_restored_rowsum s t μ S m A hsym hm hA hrow hμ i

/-- Operator norm of the pivot-restoration correction for the linear mean. -/
theorem Jlin_correction_norm {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (μ : P → ℂ) (m d A : ℝ)
    (hsym : s.g.IsSymm) (hm : 0 ≤ m) (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hrow : ∀ r, (∑ j, s.F t r j) ≤ A)
    (hdiag : ∀ x, ‖s.h t x x‖ ≤ d)
    (hμ : ∀ x, ‖μ x‖ ≤ m) :
    ‖JlinCorrection (s.h t) μ‖ ≤ 2 * m * d * A := by
  classical
  have hhsym : ∀ p q, s.h t q p = s.h t p q :=
    fun p q => State_h_symm s t hsym p q
  apply matrix_symmetric_row_bound _ _ (by positivity)
  · intro i j
    simp only [JlinCorrection]
    congr 1
    by_cases hij : j = i
    · subst hij
      simp
    · have hji : ¬ i = j := fun h => hij h.symm
      simp only [if_neg hij, if_neg hji]
      have hsq : s.h t j i ^ 2 = s.h t i j ^ 2 := by rw [hhsym i j]
      simp only [hsq]
      ring
  · intro i
    simp only [JlinCorrection]
    have hfirst : ∀ j, ‖μ i * s.h t i i * s.h t i j ^ 2‖ =
        ‖μ i‖ * ‖s.h t i i‖ * s.F t i j := by
      intro j
      rw [norm_mul, norm_mul, norm_pow, State.F, entryAbsSquare]
    have hsecond : ∀ j, ‖(if j = i then (0 : ℂ)
        else μ j * s.h t i j ^ 2 * s.h t j j)‖ ≤
        ‖μ j‖ * ‖s.h t j j‖ * s.F t i j := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [ite_true, norm_zero]
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (State_F_nonneg s t _ _)
      · simp only [if_neg hji]
        calc ‖μ j * s.h t i j ^ 2 * s.h t j j‖
            = ‖μ j‖ * ‖s.h t j j‖ * s.F t i j := by
              rw [norm_mul, norm_mul, norm_pow, State.F, entryAbsSquare]
              ring
          _ ≤ _ := le_rfl
    calc
      _ ≤ ∑ j, (‖μ i‖ * ‖s.h t i i‖ * s.F t i j +
          (‖μ j‖ * ‖s.h t j j‖ * s.F t i j)) := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ ‖μ i * s.h t i i * s.h t i j ^ 2‖ +
              ‖(if j = i then (0 : ℂ) else μ j * s.h t i j ^ 2 * s.h t j j)‖ :=
            norm_add_le _ _
          _ ≤ _ := add_le_add (le_of_eq (hfirst j)) (hsecond j)
      _ = (∑ j, ‖μ i‖ * ‖s.h t i i‖ * s.F t i j) +
          ∑ j, ‖μ j‖ * ‖s.h t j j‖ * s.F t i j := by
        rw [Finset.sum_add_distrib]
      _ ≤ m * d * A + m * d * A := by
        apply add_le_add _ _
        · calc
            _ = ‖μ i‖ * ‖s.h t i i‖ * ∑ j, s.F t i j := by
              rw [Finset.mul_sum]
            _ ≤ m * d * A :=
              mul_le_mul (mul_le_mul (hμ i) (hdiag i) (norm_nonneg _) hm)
                (hrow i) (Finset.sum_nonneg fun j _ => State_F_nonneg s t _ _)
                (mul_nonneg hm hd)
        · calc
            _ ≤ ∑ j, m * d * s.F t i j := by
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul (mul_le_mul (hμ j) (hdiag j) (norm_nonneg _) hm)
                le_rfl (State_F_nonneg s t _ _) (mul_nonneg hm hd)
            _ = m * d * ∑ j, s.F t i j := by rw [Finset.mul_sum]
            _ ≤ m * d * A :=
              mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg hm hd)
      _ = 2 * m * d * A := by ring

/-- Operator norm of the restored quadratic mean matrix. -/
theorem Jquad_restored_norm {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (c : P → ℂ) (S : Finset P) (q A : ℝ)
    (hsym : s.g.IsSymm) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hrow : ∀ r, (∑ j, s.F t r j) ≤ A)
    (hc : ∀ x ∈ S, ‖c x‖ ≤ q) :
    ‖JquadRestored (s.K t) c S‖ ≤ q * A ^ 2 := by
  classical
  have hK : ∀ p q, s.K t q p = s.K t p q :=
    fun p q => State_K_symm s t hsym p q
  have hKn : ∀ a b, ‖s.K t a b‖ = s.F t a b :=
    fun a b => State_K_norm s t a b
  apply matrix_symmetric_row_bound _ _ (mul_nonneg hq (sq_nonneg A))
  · intro i j
    simp only [JquadRestored]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    simp only [hK x j, hK i j, hK i x]
    ring
  · intro i
    simp only [JquadRestored]
    calc
      _ ≤ ∑ x ∈ S, ‖c x‖ * s.F t i x * A := by
        calc
          _ ≤ ∑ j, ∑ x ∈ S, ‖c x‖ * ‖s.K t i x‖ * ‖s.K t x j‖ := by
            apply Finset.sum_le_sum
            intro j _
            calc
              _ ≤ ∑ x ∈ S, ‖c x * s.K t i x * s.K t x j‖ :=
                norm_sum_le _ _
              _ = _ := by
                apply Finset.sum_congr rfl
                intro x _
                simp only [norm_mul]
          _ = ∑ x ∈ S, ∑ j, ‖c x‖ * ‖s.K t i x‖ * ‖s.K t x j‖ := by
            rw [Finset.sum_comm]
          _ ≤ ∑ x ∈ S, ‖c x‖ * s.F t i x * A := by
            apply Finset.sum_le_sum
            intro x _
            calc
              _ = ‖c x‖ * ‖s.K t i x‖ * ∑ j, ‖s.K t x j‖ := by
                rw [Finset.mul_sum]
              _ = ‖c x‖ * s.F t i x * ∑ j, s.F t x j := by
                simp only [hKn]
              _ ≤ ‖c x‖ * s.F t i x * A :=
                mul_le_mul_of_nonneg_left (hrow x)
                  (mul_nonneg (norm_nonneg _) (sq_nonneg _))
      _ ≤ ∑ x ∈ S, q * s.F t i x * A := by
        apply Finset.sum_le_sum
        intro x hx
        have h1 : ‖c x‖ * s.F t i x ≤ q * s.F t i x :=
          mul_le_mul_of_nonneg_right (hc x hx) (State_F_nonneg s t _ _)
        exact mul_le_mul_of_nonneg_right h1 hA
      _ = q * A * ∑ x ∈ S, s.F t i x := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ q * A * A := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hq hA)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun x _ _ => sq_nonneg _)).trans (hrow i)
      _ = q * A ^ 2 := by ring

/-- Operator norm of the pivot-restoration correction for the quadratic mean. -/
theorem Jquad_correction_norm {P : Type*} [Fintype P] [DecidableEq P]
    (s : State P) (t : ℝ) (c : P → ℂ) (q e A : ℝ)
    (hsym : s.g.IsSymm) (hq : 0 ≤ q) (he : 0 ≤ e) (hA : 0 ≤ A)
    (hrow : ∀ r, (∑ j, s.F t r j) ≤ A)
    (hKdiag : ∀ x, ‖s.K t x x‖ ≤ e)
    (hc : ∀ x, ‖c x‖ ≤ q) :
    ‖JquadCorrection (s.K t) c‖ ≤
      2 * q * e * A := by
  classical
  have hK : ∀ p q, s.K t q p = s.K t p q :=
    fun p q => State_K_symm s t hsym p q
  have hKn : ∀ a b, ‖s.K t a b‖ = s.F t a b :=
    fun a b => State_K_norm s t a b
  apply matrix_symmetric_row_bound _ _ (by positivity)
  · intro i j
    simp only [JquadCorrection]
    congr 1
    by_cases hij : j = i
    · subst hij
      simp
    · have hji : ¬ i = j := fun h => hij h.symm
      simp only [if_neg hij, if_neg hji]
      have hsq : s.K t j i = s.K t i j := hK i j
      simp only [hsq]
      ring
  · intro i
    simp only [JquadCorrection]
    have hfirst : ∀ j, ‖c i * s.K t i i * s.K t i j‖ =
        ‖c i‖ * ‖s.K t i i‖ * s.F t i j := by
      intro j
      simp only [norm_mul, hKn]
    have hsecond : ∀ j, ‖(if j = i then (0 : ℂ)
        else c j * s.K t i j * s.K t j j)‖ ≤
        ‖c j‖ * ‖s.K t j j‖ * s.F t i j := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [ite_true, norm_zero]
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (State_F_nonneg s t _ _)
      · simp only [if_neg hji]
        calc ‖c j * s.K t i j * s.K t j j‖
            = ‖c j‖ * ‖s.K t j j‖ * s.F t i j := by
              simp only [norm_mul, hKn]
              ring
          _ ≤ _ := le_rfl
    calc
      _ ≤ ∑ j, (‖c i‖ * ‖s.K t i i‖ * s.F t i j +
          (‖c j‖ * ‖s.K t j j‖ * s.F t i j)) := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ ‖c i * s.K t i i * s.K t i j‖ +
              ‖(if j = i then (0 : ℂ) else c j * s.K t i j * s.K t j j)‖ :=
            norm_add_le _ _
          _ ≤ _ := add_le_add (le_of_eq (hfirst j)) (hsecond j)
      _ = (∑ j, ‖c i‖ * ‖s.K t i i‖ * s.F t i j) +
          ∑ j, ‖c j‖ * ‖s.K t j j‖ * s.F t i j := by
        rw [Finset.sum_add_distrib]
      _ ≤ q * e * A + q * e * A := by
        apply add_le_add _ _
        · calc
            _ = ‖c i‖ * ‖s.K t i i‖ * ∑ j, s.F t i j := by
              rw [Finset.mul_sum]
            _ ≤ q * e * A :=
              mul_le_mul (mul_le_mul (hc i) (hKdiag i) (norm_nonneg _) hq)
                (hrow i) (Finset.sum_nonneg fun j _ => State_F_nonneg s t _ _)
                (mul_nonneg hq he)
        · calc
            _ ≤ ∑ j, q * e * s.F t i j := by
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul (mul_le_mul (hc j) (hKdiag j) (norm_nonneg _) hq)
                le_rfl (State_F_nonneg s t _ _) (mul_nonneg hq he)
            _ = q * e * ∑ j, s.F t i j := by rw [Finset.mul_sum]
            _ ≤ q * e * A :=
              mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg hq he)
      _ = 2 * q * e * A := by ring

/-- Padded pivot sums equal restored sums minus the pivot correction.
The zero-extension hypothesis makes the correction exact on every entry. -/
theorem padded_eq_restored_sub_correction {P : Type*} [Fintype P] [DecidableEq P]
    (f : P → ℂ) (S : Finset P) (d1 d2 : ℂ) (i j : P)
    (hdi : d1 = f i) (hdj : d2 = f j)
    (hμ0 : ∀ x ∉ S, f x = 0) :
    (∑ x ∈ S, (if i = x ∨ j = x then (0 : ℂ) else f x))
    = (∑ x ∈ S, f x) - (d1 + (if j = i then 0 else d2)) := by
  classical
  have hD : d1 + (if j = i then 0 else d2)
      = ∑ x ∈ S, (if i = x ∨ j = x then f x else 0) := by
    by_cases hij : j = i
    · simp only [hij]
      simp only [eq_self_iff_true, ite_true, add_zero, or_self]
      rw [hdi, Finset.sum_ite_eq]
      by_cases hiS : i ∈ S
      · rw [if_pos hiS]
      · rw [if_neg hiS]
        exact hμ0 i hiS
    · have hji : ¬ i = j := fun h => hij h.symm
      rw [if_neg hij, hdi, hdj]
      have hsplit : (∑ x ∈ S, (if i = x ∨ j = x then f x else 0))
          = (∑ x ∈ S, (if x = i then f x else 0))
          + ∑ x ∈ S, (if x = j then f x else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx1 : x = i <;> by_cases hx2 : x = j
        · exact absurd (hx2.symm.trans hx1) hij
        · have cL : i = x ∨ j = x := Or.inl hx1.symm
          rw [if_pos cL, if_pos hx1, if_neg hx2, add_zero]
        · have cL : i = x ∨ j = x := Or.inr hx2.symm
          rw [if_pos cL, if_neg hx1, if_pos hx2, zero_add]
        · have cL : ¬ (i = x ∨ j = x) :=
            fun h => h.elim (fun h1 => hx1 h1.symm) (fun h2 => hx2 h2.symm)
          rw [if_neg cL, if_neg hx1, if_neg hx2, add_zero]
      rw [hsplit]
      have e1 : (∑ x ∈ S, (if x = i then f x else 0)) = f i := by
        rw [Finset.sum_ite_eq']
        by_cases hiS : i ∈ S
        · rw [if_pos hiS]
        · rw [if_neg hiS]
          exact (hμ0 i hiS).symm
      have e2 : (∑ x ∈ S, (if x = j then f x else 0)) = f j := by
        rw [Finset.sum_ite_eq']
        by_cases hjS : j ∈ S
        · rw [if_pos hjS]
        · rw [if_neg hjS]
          exact (hμ0 j hjS).symm
      rw [e1, e2]
  have hmain : (∑ x ∈ S, (if i = x ∨ j = x then (0 : ℂ) else f x))
      + (∑ x ∈ S, (if i = x ∨ j = x then f x else 0)) = ∑ x ∈ S, f x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hC : i = x ∨ j = x <;> simp [hC]
  linear_combination hmain + hD

/-- The mean increment splits into scalar integrals against fixed matrices. -/
theorem Jint_eq {P Ω : Type*} [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State P) (x : P)
    (ξ : Ω → ℝ)
    (hγ : Integrable (fun ω => gamma t s x (ξ ω)) μ)
    (hγ2 : Integrable (fun ω => gamma t s x (ξ ω) ^ 2) μ) :
    (∫ ω, Jinc t s x (ξ ω) ∂μ)
    = (∫ ω, (-2 * gamma t s x (ξ ω)) ∂μ) • Jmodel (s.h t) x 1 0
    + (∫ ω, (gamma t s x (ξ ω) ^ 2 - (1 - s.K t x x)⁻¹) ∂μ) •
      Jmodel (s.h t) x 0 1 := by
  have hpoint : ∀ ω, Jinc t s x (ξ ω)
      = ((-2 * gamma t s x (ξ ω)) • Jmodel (s.h t) x 1 0
      + (gamma t s x (ξ ω) ^ 2 - (1 - s.K t x x)⁻¹) •
        Jmodel (s.h t) x 0 1) := by
    intro ω
    rw [Jinc_eq_model]
    exact Jmodel_decompose _ _ _ _
  have h1f : Integrable
      (fun ω => (-2 * gamma t s x (ξ ω)) • Jmodel (s.h t) x 1 0) μ :=
    (hγ.const_mul (-2)).smul_const _
  have h2f : Integrable (fun ω => (gamma t s x (ξ ω) ^ 2 - (1 - s.K t x x)⁻¹) •
      Jmodel (s.h t) x 0 1) μ :=
    (hγ2.sub (integrable_const _)).smul_const _
  have hcongr : (∫ ω, Jinc t s x (ξ ω) ∂μ)
      = ∫ ω, (((-2 * gamma t s x (ξ ω)) • Jmodel (s.h t) x 1 0)
        + ((gamma t s x (ξ ω) ^ 2 - (1 - s.K t x x)⁻¹) •
          Jmodel (s.h t) x 0 1)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hpoint)
  rw [hcongr, MeasureTheory.integral_add h1f h2f,
    integral_smul_const, integral_smul_const]

/-- Zero-extended linear mean coefficients for the J estimate. -/
def JmeanLin {P Ω : Type*} [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) (t : ℝ) (s : State P) (S : Finset P)
    (ξ : P → Ω → ℝ) : P → ℂ :=
  fun x => if x ∈ S then (∫ ω, (-2 * gamma t s x (ξ x ω)) ∂μ) else 0

theorem JmeanLin_mem {P Ω : Type*} [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) (t : ℝ) (s : State P) (S : Finset P) (ξ : P → Ω → ℝ)
    (x : P) (hx : x ∈ S) :
    JmeanLin μ t s S ξ x = ∫ ω, (-2 * gamma t s x (ξ x ω)) ∂μ := by
  simp [JmeanLin, hx]

theorem JmeanLin_notMem {P Ω : Type*} [Fintype P] [DecidableEq P]
    [MeasurableSpace Ω] (μ : Measure Ω) (t : ℝ) (s : State P) (S : Finset P)
    (ξ : P → Ω → ℝ) (x : P) (hx : x ∉ S) : JmeanLin μ t s S ξ x = 0 := by
  simp [JmeanLin, hx]

/-- Zero-extended quadratic mean coefficients for the J estimate. -/
def JmeanQuad {P Ω : Type*} [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
    (μ : Measure Ω) (t : ℝ) (s : State P) (S : Finset P)
    (ξ : P → Ω → ℝ) : P → ℂ :=
  fun x => if x ∈ S then
    ((∫ ω, gamma t s x (ξ x ω) ^ 2 ∂μ) - (1 - s.K t x x)⁻¹) else 0

theorem JmeanQuad_mem {P Ω : Type*} [Fintype P] [DecidableEq P]
    [MeasurableSpace Ω] (μ : Measure Ω) (t : ℝ) (s : State P) (S : Finset P)
    (ξ : P → Ω → ℝ) (x : P) (hx : x ∈ S) :
    JmeanQuad μ t s S ξ x =
      ((∫ ω, gamma t s x (ξ x ω) ^ 2 ∂μ) - (1 - s.K t x x)⁻¹) := by
  simp [JmeanQuad, hx]

theorem JmeanQuad_notMem {P Ω : Type*} [Fintype P] [DecidableEq P]
    [MeasurableSpace Ω] (μ : Measure Ω) (t : ℝ) (s : State P) (S : Finset P)
    (ξ : P → Ω → ℝ) (x : P) (hx : x ∉ S) : JmeanQuad μ t s S ξ x = 0 := by
  simp [JmeanQuad, hx]

end AndersonAC.AgentS45
