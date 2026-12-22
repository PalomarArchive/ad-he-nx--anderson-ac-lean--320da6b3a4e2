module

public import AndersonAC.S45.JParts.Cell

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

open AndersonAC.S45

def matrixStackCost (A G : ℝ) :=
  32 * G ^ 2 * A ^ 2 + 4 * (G ^ 2 + 2) ^ 2 * A ^ 2 + 4 * (G ^ 2 + 2) ^ 2 * A ^ 4

theorem J_stack_explicit {P : Type} [Fintype P] [DecidableEq P] {C A G t : ℝ}
    (hC : 1 ≤ C) (hApos : 0 < A) (hGpos : 0 < G)
    {s : State P} {Λplus Wstar : Form P} (hs : Prestate t C Λplus Wstar s)
    (hf : AnalyticRows s t A) (httK : t < 1 / (2 * (A ^ 2 + 1)))
    (S : Finset P) (z : P → ℝ) (u : P → ℂ)
    (hGbound : ∀ x ∈ S, ‖gamma t s x (z x)‖ ≤ G) :
    (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u)) ≤
      matrixStackCost A G * power t (AndersonAC.S45.delta / 2) * l2sq u := by
  classical
  have htt1 := hs.scale.2
  have ht : 0 < t := hs.scale.1
  have ht1 : t ≤ 1 := htt1.le
  have hsqrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hrow : ∀ r, (∑ j, s.F t r j) ≤ A := fun r => (hf.1 r).2.2.1
  have hdiag : ∀ x, ‖s.h t x x‖ ≤ A * Real.sqrt t := fun x => (hf.1 x).2.2.2
  have hT : ∀ i, ‖diagonal (s.h t i) * s.h t‖ ^ 2
      ≤ A * power t (AndersonAC.S45.delta / 2) := hf.2.1
  have hF2 : ∀ a b, ‖s.h t a b‖ ^ 2 = s.F t a b := by
    intro a b
    simp only [State.F, entryAbsSquare]
  have hFsymm : ∀ a b, s.F t a b = s.F t b a := by
    intro a b
    simp only [State.F, entryAbsSquare]
    rw [State_h_symm s t hs.symmetric a b]
  have hrow2 : ∀ r, (∑ j, ‖s.h t r j‖ ^ 2) ≤ A := by
    intro r
    calc ∑ j, ‖s.h t r j‖ ^ 2 = ∑ j, s.F t r j :=
          Finset.sum_congr rfl fun j _ => hF2 r j
      _ ≤ A := hrow r
  have hF4col : ∀ x, (∑ i, s.F t i x ^ 2) ≤ rowCap t := by
    intro x
    calc ∑ i, s.F t i x ^ 2 = ∑ i, ‖s.h t i x‖ ^ 4 := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [← hF2 i x]
            ring
      _ = ∑ i, ‖s.h t x i‖ ^ 4 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← State_h_symm s t hs.symmetric i x]
      _ ≤ rowCap t := by
            simpa [State.fourthRow] using hs.row_cap x
  have hopK : ‖s.K t‖ ≤ A := by
    apply matrix_symmetric_row_bound _ _ hApos.le
    · intro i j
      simp only [State_K_norm]
      simp only [State.F, entryAbsSquare]
      rw [State_h_symm s t hs.symmetric i j]
    · intro i
      calc ∑ j, ‖s.K t i j‖ = ∑ j, s.F t i j :=
            Finset.sum_congr rfl fun j _ => State_K_norm s t i j
        _ ≤ A := hrow i
  have hKxx : ∀ x, ‖s.K t x x‖ ≤ A ^ 2 * t := by
    intro x
    calc ‖s.K t x x‖ = ‖s.h t x x‖ ^ 2 := by
            rw [State_K_norm]; simp [State.F, entryAbsSquare]
      _ ≤ (A * Real.sqrt t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdiag x) 2
      _ = A ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht.le]
  have hden : 0 < 2 * (A ^ 2 + 1) := by positivity
  have hKsmall : ∀ x, ‖s.K t x x‖ ≤ 1 / 2 := by
    intro x
    have h2 : A ^ 2 * t ≤ A ^ 2 * (1 / (2 * (A ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left httK.le (sq_nonneg A)
    have h3 : A ^ 2 * (1 / (2 * (A ^ 2 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hden]
      nlinarith [sq_nonneg A]
    linarith [hKxx x]
  have hKne : ∀ x, (1 : ℂ) - s.K t x x ≠ 0 := by
    intro x hcon
    have heq : s.K t x x = 1 := by
      have h := eq_of_sub_eq_zero hcon
      simpa using h.symm
    have h1 : ‖s.K t x x‖ = 1 := by rw [heq, norm_one]
    linarith [hKsmall x]
  have hKinv : ∀ x, ‖((1 - s.K t x x)⁻¹ : ℂ)‖ ≤ 2 := by
    intro x
    have hdenx : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) - s.K t x x‖ := by
      have htri : ‖(1 : ℂ)‖
          ≤ ‖(1 : ℂ) - s.K t x x‖ + ‖s.K t x x‖ := by
        calc ‖(1 : ℂ)‖ = ‖((1 : ℂ) - s.K t x x) + s.K t x x‖ := by
                congr 1
                abel
          _ ≤ _ := norm_add_le _ _
      simp only [norm_one] at htri
      linarith [hKsmall x]
    have hpos1 : 0 < ‖(1 : ℂ) - s.K t x x‖ :=
      lt_of_lt_of_le (by norm_num) hdenx
    calc ‖((1 - s.K t x x)⁻¹ : ℂ)‖ = (‖(1 : ℂ) - s.K t x x‖)⁻¹ := norm_inv _
      _ = 1 / ‖(1 : ℂ) - s.K t x x‖ := (one_div _).symm
      _ ≤ 2 := by
        rw [div_le_iff₀ hpos1]
        linarith [hdenx]
  have hKinv : ∀ x, ‖((1 - s.K t x x)⁻¹ : ℂ)‖ ≤ 2 := by
    intro x
    have hdenx : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) - s.K t x x‖ := by
      have htri : ‖(1 : ℂ)‖
          ≤ ‖(1 : ℂ) - s.K t x x‖ + ‖s.K t x x‖ := by
        calc ‖(1 : ℂ)‖ = ‖((1 : ℂ) - s.K t x x) + s.K t x x‖ := by
                congr 1
                abel
          _ ≤ _ := norm_add_le _ _
      simp only [norm_one] at htri
      linarith [hKsmall x]
    have hpos1 : 0 < ‖(1 : ℂ) - s.K t x x‖ :=
      lt_of_lt_of_le (by norm_num) hdenx
    calc ‖((1 - s.K t x x)⁻¹ : ℂ)‖ = (‖(1 : ℂ) - s.K t x x‖)⁻¹ := norm_inv _
      _ = 1 / ‖(1 : ℂ) - s.K t x x‖ := (one_div _).symm
      _ ≤ 2 := by
        rw [div_le_iff₀ hpos1]
        linarith [hdenx]
  have hcol : ∀ j, (∑ i, s.F t i j) ≤ A := by
    intro j
    calc ∑ i, s.F t i j = ∑ i, s.F t j i :=
          Finset.sum_congr rfl fun i _ => hFsymm i j
      _ ≤ A := hrow j
  have hpow_nn' : 0 ≤ power t (AndersonAC.S45.delta / 2) :=
    (Real.rpow_pos_of_pos ht _).le
  have hpow_le1 : power t (1 + AndersonAC.S45.delta)
      ≤ power t (AndersonAC.S45.delta / 2) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1
      (by norm_num [AndersonAC.S45.delta])
  have hpow_le2 : power t (2 + AndersonAC.S45.delta)
      ≤ power t (AndersonAC.S45.delta / 2) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1
      (by norm_num [AndersonAC.S45.delta])
  have hpow_le3 : power t (3 + AndersonAC.S45.delta)
      ≤ power t (AndersonAC.S45.delta / 2) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1
      (by norm_num [AndersonAC.S45.delta])
  have hrc : rowCap t = power t (1 + AndersonAC.S45.delta) := rfl
  -- per-pivot coefficient bounds
  have ha_bound : ∀ x ∈ S, ‖(-2 * gamma t s x (z x) : ℂ)‖ ≤ 2 * G := by
    intro x hx
    have hγ := hGbound x hx
    have hn2 : ‖(-2 : ℂ)‖ = 2 := by
      simp only [show (-2 : ℂ) = -(2 : ℂ) by ring, norm_neg, RCLike.norm_ofNat]
    calc ‖(-2 * gamma t s x (z x) : ℂ)‖
        = ‖(-2 : ℂ)‖ * ‖gamma t s x (z x)‖ := norm_mul _ _
      _ = 2 * ‖gamma t s x (z x)‖ := by rw [hn2]
      _ ≤ 2 * G := mul_le_mul_of_nonneg_left hγ (by norm_num)
  have hb_bound : ∀ x ∈ S,
      ‖(gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹ : ℂ)‖ ≤ G ^ 2 + 2 := by
    intro x hx
    have hγ := hGbound x hx
    have h1 : ‖gamma t s x (z x) ^ 2‖ ≤ G ^ 2 :=
      calc ‖gamma t s x (z x) ^ 2‖ = ‖gamma t s x (z x)‖ ^ 2 := norm_pow _ _
        _ ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hγ 2
    calc ‖gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹‖
        ≤ ‖gamma t s x (z x) ^ 2‖ + ‖((1 - s.K t x x)⁻¹ : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ G ^ 2 + 2 := add_le_add h1 (hKinv x)
  have hKeq : ∀ p q, s.K t p q = s.h t p q ^ 2 := fun p q => rfl
  -- row operator bound applied to each output row
  have hdouble : (∑ i, ∑ j, s.F t i j * ‖u j‖ ^ 2) ≤ A * l2sq u := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, s.F t i j * ‖u j‖ ^ 2
        = ∑ j, (∑ i, s.F t i j) * ‖u j‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
      _ ≤ ∑ j, A * ‖u j‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = A * l2sq u := by
          simp only [l2sq, ← Finset.mul_sum]
  -- row sum with the analytic operator bound, in sum form
  have hWopS : ∀ i, (∑ x ∈ S, ‖s.h t i x‖ ^ 2
      * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2)
      ≤ (A * power t (AndersonAC.S45.delta / 2))
        * (∑ j, s.F t i j * ‖u j‖ ^ 2) := by
    intro i
    have hMW : ((diagonal (s.h t i) * s.h t)
        *ᵥ (fun j => s.h t i j * u j))
        = fun x => s.h t i x * ((s.h t *ᵥ (fun j => s.h t i j * u j)) x) := by
      rw [← Matrix.mulVec_mulVec]
      funext x
      exact Matrix.mulVec_diagonal _ _ _
    have hvF : l2sq (fun j => s.h t i j * u j)
        = ∑ j, s.F t i j * ‖u j‖ ^ 2 := by
      simp only [l2sq, norm_mul, mul_pow, hF2]
    have hinner : l2sq (fun x => s.h t i x
        * ((s.h t *ᵥ (fun j => s.h t i j * u j)) x))
        = ∑ x, ‖s.h t i x‖ ^ 2
          * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2 := by
      simp only [l2sq, norm_mul, mul_pow]
    calc ∑ x ∈ S, ‖s.h t i x‖ ^ 2
          * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2
        ≤ l2sq (fun x => s.h t i x
          * ((s.h t *ᵥ (fun j => s.h t i j * u j)) x)) := by
          rw [hinner]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun x _ _ => by positivity)
      _ = l2sq (((diagonal (s.h t i) * s.h t))
          *ᵥ (fun j => s.h t i j * u j)) := by rw [hMW]
      _ ≤ ‖diagonal (s.h t i) * s.h t‖ ^ 2
          * l2sq (fun j => s.h t i j * u j) :=
          weighted_l2sq_mulVec_le_opNorm_sq _ _
      _ ≤ (A * power t (AndersonAC.S45.delta / 2))
          * (∑ j, s.F t i j * ‖u j‖ ^ 2) := by
        rw [hvF]
        exact mul_le_mul (hT i) le_rfl
          (Finset.sum_nonneg fun j _ =>
            mul_nonneg (State_F_nonneg s t _ _) (sq_nonneg _))
          (mul_nonneg hApos.le hpow_nn')
  -- the four double sums
  have hS1 : 2 * (∑ x ∈ S, ∑ i, 2 * (2 * G) ^ 2 * (‖s.h t i x‖ ^ 2
      * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2))
      ≤ (16 * G ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2) * l2sq u := by
    rw [Finset.sum_comm]
    have hrow1 : ∀ i, (∑ x ∈ S, 2 * (2 * G) ^ 2 * (‖s.h t i x‖ ^ 2
        * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2))
        ≤ (2 * (2 * G) ^ 2)
          * ((A * power t (AndersonAC.S45.delta / 2))
            * (∑ j, s.F t i j * ‖u j‖ ^ 2)) := by
      intro i
      calc ∑ x ∈ S, 2 * (2 * G) ^ 2 * (‖s.h t i x‖ ^ 2
            * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2)
          = 2 * (2 * G) ^ 2 * ∑ x ∈ S, (‖s.h t i x‖ ^ 2
            * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2) := by
            rw [Finset.mul_sum]
        _ ≤ 2 * (2 * G) ^ 2 * ((A * power t (AndersonAC.S45.delta / 2))
            * (∑ j, s.F t i j * ‖u j‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hWopS i) (by positivity)
    calc 2 * (∑ i, ∑ x ∈ S, 2 * (2 * G) ^ 2 * (‖s.h t i x‖ ^ 2
          * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2))
        ≤ 2 * (∑ i, (2 * (2 * G) ^ 2)
          * ((A * power t (AndersonAC.S45.delta / 2))
            * (∑ j, s.F t i j * ‖u j‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => hrow1 i) (by norm_num)
      _ = 2 * ((2 * (2 * G) ^ 2) * ((A * power t (AndersonAC.S45.delta / 2))
          * (∑ i, ∑ j, s.F t i j * ‖u j‖ ^ 2))) := by
          simp only [← Finset.mul_sum]
      _ ≤ 2 * ((2 * (2 * G) ^ 2) * ((A * power t (AndersonAC.S45.delta / 2))
          * (A * l2sq u))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdouble (by positivity))
              (by positivity)) (by norm_num)
      _ = (16 * G ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2) * l2sq u := by
          ring
  -- per-pivot l2sq bound
  have hper : ∀ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u)
      ≤ 2 * (∑ i, (2 * (2 * G) ^ 2 * (‖s.h t i x‖ ^ 2
          * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2)
        + 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
          * (((‖s.h t i x‖ ^ 2) ^ 2) * ‖u x‖ ^ 2)))
      + 2 * (∑ i, (2 * (G ^ 2 + 2) ^ 2 * ((‖s.K t i x‖ ^ 2)
          * ‖(s.K t *ᵥ u) x‖ ^ 2)
        + 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
          * (((‖s.K t i x‖ ^ 2)) * ‖u x‖ ^ 2))) := by
    intro x hx
    have hsplitM : Jinc t s x (z x)
        = Jmodel (s.h t) x (-2 * gamma t s x (z x)) 0
        + Jmodel (s.h t) x 0
          (gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹) := by
      rw [Jinc_eq_model]
      exact Jmodel_split _ _ _ _
    have hsplitV : (Jinc t s x (z x) *ᵥ u)
        = ((Jmodel (s.h t) x (-2 * gamma t s x (z x)) 0) *ᵥ u)
        + ((Jmodel (s.h t) x 0
          (gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹)) *ᵥ u) := by
      rw [hsplitM, Matrix.add_mulVec]
    have hL : l2sq ((Jmodel (s.h t) x (-2 * gamma t s x (z x)) 0) *ᵥ u)
        ≤ ∑ i, (2 * (2 * G) ^ 2 * (‖s.h t i x‖ ^ 2
          * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2)
        + 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
          * (((‖s.h t i x‖ ^ 2) ^ 2) * ‖u x‖ ^ 2)) := by
      have hx0 := Jmodel_pivot_zero (s.h t) x (-2 * gamma t s x (z x)) 0 u
      have hsum : l2sq ((Jmodel (s.h t) x (-2 * gamma t s x (z x)) 0) *ᵥ u)
          = ∑ i ∈ Finset.univ.erase x,
            ‖((Jmodel (s.h t) x (-2 * gamma t s x (z x)) 0) *ᵥ u) i‖ ^ 2 := by
        simp only [l2sq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hx0]
        simp
      rw [hsum]
      calc ∑ i ∈ Finset.univ.erase x,
            ‖((Jmodel (s.h t) x (-2 * gamma t s x (z x)) 0) *ᵥ u) i‖ ^ 2
          ≤ ∑ i ∈ Finset.univ.erase x, (2 * (2 * G) ^ 2 * (‖s.h t i x‖ ^ 2
            * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2)
          + 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
            * (((‖s.h t i x‖ ^ 2) ^ 2) * ‖u x‖ ^ 2)) := by
            apply Finset.sum_le_sum
            intro i hi
            exact Jlin_cell_bound (s.h t) x i (-2 * gamma t s x (z x)) u
              (2 * G) (A * Real.sqrt t) (by positivity) (ha_bound x hx)
              (hdiag x) (Finset.ne_of_mem_erase hi)
        _ ≤ ∑ i, (2 * (2 * G) ^ 2 * (‖s.h t i x‖ ^ 2
            * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2)
          + 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
            * (((‖s.h t i x‖ ^ 2) ^ 2) * ‖u x‖ ^ 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset x Finset.univ) (fun i _ _ => by positivity)
    have hQ : l2sq ((Jmodel (s.h t) x 0
        (gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹)) *ᵥ u)
        ≤ ∑ i, (2 * (G ^ 2 + 2) ^ 2 * ((‖s.K t i x‖ ^ 2)
          * ‖(s.K t *ᵥ u) x‖ ^ 2)
        + 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
          * (((‖s.K t i x‖ ^ 2)) * ‖u x‖ ^ 2)) := by
      have hx0 := Jmodel_pivot_zero (s.h t) x 0
        (gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹) u
      have hsum : l2sq ((Jmodel (s.h t) x 0
          (gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹)) *ᵥ u)
          = ∑ i ∈ Finset.univ.erase x,
            ‖((Jmodel (s.h t) x 0
              (gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹)) *ᵥ u) i‖ ^ 2 := by
        simp only [l2sq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hx0]
        simp
      rw [hsum]
      calc ∑ i ∈ Finset.univ.erase x,
            ‖((Jmodel (s.h t) x 0
              (gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹)) *ᵥ u) i‖ ^ 2
          ≤ ∑ i ∈ Finset.univ.erase x, (2 * (G ^ 2 + 2) ^ 2
            * ((‖s.K t i x‖ ^ 2) * ‖(s.K t *ᵥ u) x‖ ^ 2)
          + 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
            * (((‖s.K t i x‖ ^ 2)) * ‖u x‖ ^ 2)) := by
            apply Finset.sum_le_sum
            intro i hi
            exact Jquad_cell_bound (s.h t) (s.K t) x i
              (gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹) u
              (G ^ 2 + 2) (A ^ 2 * t) (by positivity) (hb_bound x hx)
              hKeq (hKxx x) (Finset.ne_of_mem_erase hi)
        _ ≤ ∑ i, (2 * (G ^ 2 + 2) ^ 2 * ((‖s.K t i x‖ ^ 2)
            * ‖(s.K t *ᵥ u) x‖ ^ 2)
          + 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
            * (((‖s.K t i x‖ ^ 2)) * ‖u x‖ ^ 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset x Finset.univ) (fun i _ _ => by positivity)
    calc l2sq (Jinc t s x (z x) *ᵥ u)
        ≤ 2 * l2sq ((Jmodel (s.h t) x (-2 * gamma t s x (z x)) 0) *ᵥ u)
        + 2 * l2sq ((Jmodel (s.h t) x 0
          (gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹)) *ᵥ u) := by
          rw [hsplitV]
          exact l2sq_add_le _ _
      _ ≤ 2 * (∑ i, (2 * (2 * G) ^ 2 * (‖s.h t i x‖ ^ 2
          * ‖(s.h t *ᵥ fun j => s.h t i j * u j) x‖ ^ 2)
        + 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
          * (((‖s.h t i x‖ ^ 2) ^ 2) * ‖u x‖ ^ 2)))
      + 2 * (∑ i, (2 * (G ^ 2 + 2) ^ 2 * ((‖s.K t i x‖ ^ 2)
          * ‖(s.K t *ᵥ u) x‖ ^ 2)
        + 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
          * (((‖s.K t i x‖ ^ 2)) * ‖u x‖ ^ 2))) :=
          add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
            (mul_le_mul_of_nonneg_left hQ (by norm_num))
  have hN2F : ∀ x, (∑ i, ((‖s.h t i x‖ ^ 2) ^ 2)) = ∑ i, s.F t i x ^ 2 :=
    fun x => Finset.sum_congr rfl fun i _ => by rw [hF2 i x]
  have hK2F : ∀ x, (∑ i, ‖s.K t i x‖ ^ 2) = ∑ i, s.F t i x ^ 2 :=
    fun x => Finset.sum_congr rfl fun i _ => by rw [State_K_norm]
  have hS2 : 2 * (∑ x ∈ S, ∑ i, 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
      * (((‖s.h t i x‖ ^ 2) ^ 2) * ‖u x‖ ^ 2))
      ≤ (16 * G ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2) * l2sq u := by
    have hinner2 : ∀ x ∈ S, (∑ i, 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
        * (((‖s.h t i x‖ ^ 2) ^ 2) * ‖u x‖ ^ 2))
        ≤ (2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2)
          * ((∑ i, s.F t i x ^ 2) * ‖u x‖ ^ 2) := by
      intro x hx
      apply le_of_eq
      calc ∑ i, 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
            * (((‖s.h t i x‖ ^ 2) ^ 2) * ‖u x‖ ^ 2)
          = 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
            * ((∑ i, ((‖s.h t i x‖ ^ 2) ^ 2)) * ‖u x‖ ^ 2) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
        _ = 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
            * ((∑ i, s.F t i x ^ 2) * ‖u x‖ ^ 2) := by rw [hN2F x]
    have hdH : (A * Real.sqrt t) ^ 2 * rowCap t
        ≤ A ^ 2 * power t (AndersonAC.S45.delta / 2) := by
      have e1 : (A * Real.sqrt t) ^ 2 * rowCap t
          = A ^ 2 * power t (2 + AndersonAC.S45.delta) := by
        have hsq : (A * Real.sqrt t) ^ 2 = A ^ 2 * t := by
          rw [mul_pow, Real.sq_sqrt ht.le]
        rw [hsq, hrc]
        dsimp [power]
        calc A ^ 2 * t * t ^ (1 + AndersonAC.S45.delta)
            = A ^ 2 * (t ^ (1 : ℝ) * t ^ (1 + AndersonAC.S45.delta)) := by
              rw [Real.rpow_one]; ring
          _ = A ^ 2 * t ^ ((1 : ℝ) + (1 + AndersonAC.S45.delta)) := by
              rw [← Real.rpow_add ht]
          _ = A ^ 2 * t ^ (2 + AndersonAC.S45.delta) := by
              have hexp : (1 : ℝ) + (1 + AndersonAC.S45.delta)
                = 2 + AndersonAC.S45.delta := by ring
              rw [hexp]
      calc (A * Real.sqrt t) ^ 2 * rowCap t
          = A ^ 2 * power t (2 + AndersonAC.S45.delta) := e1
        _ ≤ A ^ 2 * power t (AndersonAC.S45.delta / 2) :=
          mul_le_mul_of_nonneg_left hpow_le2 (sq_nonneg A)
    calc 2 * (∑ x ∈ S, ∑ i, 2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2
          * (((‖s.h t i x‖ ^ 2) ^ 2) * ‖u x‖ ^ 2))
        ≤ 2 * (∑ x ∈ S, (2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2)
          * ((∑ i, s.F t i x ^ 2) * ‖u x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x hx => hinner2 x hx) (by norm_num)
      _ = 2 * ((2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2)
          * (∑ x ∈ S, ((∑ i, s.F t i x ^ 2) * ‖u x‖ ^ 2))) := by
          simp only [← Finset.mul_sum]
      _ ≤ 2 * ((2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2)
          * (rowCap t * l2sq u)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ x ∈ S, (∑ i, s.F t i x ^ 2) * ‖u x‖ ^ 2
              ≤ ∑ x ∈ S, rowCap t * ‖u x‖ ^ 2 :=
                Finset.sum_le_sum fun x hx =>
                  mul_le_mul_of_nonneg_right (hF4col x) (sq_nonneg _)
            _ = rowCap t * ∑ x ∈ S, ‖u x‖ ^ 2 := by
                simp only [← Finset.mul_sum]
            _ ≤ rowCap t * l2sq u := by
              have heq : l2sq u = ∑ x, ‖u x‖ ^ 2 := rfl
              rw [heq]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                  (fun x _ _ => sq_nonneg _))
                (Real.rpow_pos_of_pos ht _).le
      _ ≤ (16 * G ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2) * l2sq u := by
          have e2 : 2 * (2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2) * rowCap t
              = (16 * G ^ 2) * ((A * Real.sqrt t) ^ 2 * rowCap t) := by ring
          calc 2 * ((2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2)
              * (rowCap t * l2sq u))
              = (2 * (2 * (2 * G) ^ 2 * (A * Real.sqrt t) ^ 2) * rowCap t)
                * l2sq u := by ring
            _ = ((16 * G ^ 2) * ((A * Real.sqrt t) ^ 2 * rowCap t)) * l2sq u := by
                rw [e2]
            _ ≤ ((16 * G ^ 2) * (A ^ 2 * power t (AndersonAC.S45.delta / 2)))
                * l2sq u :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdH (by positivity))
                  (l2sq_nonneg u)
            _ = (16 * G ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2)
                * l2sq u := by ring
  have hS3 : 2 * (∑ x ∈ S, ∑ i, 2 * (G ^ 2 + 2) ^ 2 * ((‖s.K t i x‖ ^ 2)
      * ‖(s.K t *ᵥ u) x‖ ^ 2))
      ≤ (4 * (G ^ 2 + 2) ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2)
        * l2sq u := by
    have hinner3 : ∀ x ∈ S, (∑ i, 2 * (G ^ 2 + 2) ^ 2 * ((‖s.K t i x‖ ^ 2)
        * ‖(s.K t *ᵥ u) x‖ ^ 2))
        ≤ (2 * (G ^ 2 + 2) ^ 2)
          * ((∑ i, s.F t i x ^ 2) * ‖(s.K t *ᵥ u) x‖ ^ 2) := by
      intro x hx
      apply le_of_eq
      calc ∑ i, 2 * (G ^ 2 + 2) ^ 2 * ((‖s.K t i x‖ ^ 2)
            * ‖(s.K t *ᵥ u) x‖ ^ 2)
          = 2 * (G ^ 2 + 2) ^ 2 * ((∑ i, ‖s.K t i x‖ ^ 2)
            * ‖(s.K t *ᵥ u) x‖ ^ 2) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
        _ = 2 * (G ^ 2 + 2) ^ 2 * ((∑ i, s.F t i x ^ 2)
            * ‖(s.K t *ᵥ u) x‖ ^ 2) := by rw [hK2F x]
    have hKu : l2sq (s.K t *ᵥ u) ≤ A ^ 2 * l2sq u := by
      calc l2sq (s.K t *ᵥ u) ≤ ‖s.K t‖ ^ 2 * l2sq u :=
            weighted_l2sq_mulVec_le_opNorm_sq _ _
        _ ≤ A ^ 2 * l2sq u :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hopK 2) (l2sq_nonneg u)
    calc 2 * (∑ x ∈ S, ∑ i, 2 * (G ^ 2 + 2) ^ 2 * ((‖s.K t i x‖ ^ 2)
          * ‖(s.K t *ᵥ u) x‖ ^ 2))
        ≤ 2 * (∑ x ∈ S, (2 * (G ^ 2 + 2) ^ 2)
          * ((∑ i, s.F t i x ^ 2) * ‖(s.K t *ᵥ u) x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x hx => hinner3 x hx) (by norm_num)
      _ = 2 * ((2 * (G ^ 2 + 2) ^ 2)
          * (∑ x ∈ S, ((∑ i, s.F t i x ^ 2) * ‖(s.K t *ᵥ u) x‖ ^ 2))) := by
          simp only [← Finset.mul_sum]
      _ ≤ 2 * ((2 * (G ^ 2 + 2) ^ 2) * (rowCap t * l2sq (s.K t *ᵥ u))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ x ∈ S, (∑ i, s.F t i x ^ 2) * ‖(s.K t *ᵥ u) x‖ ^ 2
              ≤ ∑ x ∈ S, rowCap t * ‖(s.K t *ᵥ u) x‖ ^ 2 :=
                Finset.sum_le_sum fun x hx =>
                  mul_le_mul_of_nonneg_right (hF4col x) (sq_nonneg _)
            _ = rowCap t * ∑ x ∈ S, ‖(s.K t *ᵥ u) x‖ ^ 2 := by
                simp only [← Finset.mul_sum]
            _ ≤ rowCap t * l2sq (s.K t *ᵥ u) := by
              have heq : l2sq (s.K t *ᵥ u) = ∑ x, ‖(s.K t *ᵥ u) x‖ ^ 2 := rfl
              rw [heq]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                  (fun x _ _ => sq_nonneg _))
                (Real.rpow_pos_of_pos ht _).le
      _ ≤ 2 * ((2 * (G ^ 2 + 2) ^ 2) * (rowCap t * (A ^ 2 * l2sq u))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hKu
            (Real.rpow_pos_of_pos ht _).le
      _ ≤ (4 * (G ^ 2 + 2) ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2)
          * l2sq u := by
          have hHle : rowCap t ≤ power t (AndersonAC.S45.delta / 2) := by
            rw [hrc]; exact hpow_le1
          calc 2 * ((2 * (G ^ 2 + 2) ^ 2) * (rowCap t * (A ^ 2 * l2sq u)))
              = (4 * (G ^ 2 + 2) ^ 2 * A ^ 2) * (rowCap t * l2sq u) := by ring
            _ ≤ (4 * (G ^ 2 + 2) ^ 2 * A ^ 2)
                * (power t (AndersonAC.S45.delta / 2) * l2sq u) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hHle (l2sq_nonneg u)) (by positivity)
            _ = (4 * (G ^ 2 + 2) ^ 2 * A ^ 2)
                * power t (AndersonAC.S45.delta / 2) * l2sq u := by ring
  have hHnn : 0 ≤ rowCap t := (Real.rpow_pos_of_pos ht _).le
  have heH : (A ^ 2 * t) ^ 2 * rowCap t
      ≤ A ^ 4 * power t (AndersonAC.S45.delta / 2) := by
    have ht2 : t ^ 2 ≤ (1 : ℝ) := by
      calc t ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ ht.le ht1 2
        _ = 1 := one_pow 2
    calc (A ^ 2 * t) ^ 2 * rowCap t = (A ^ 4 * t ^ 2) * rowCap t := by ring
      _ ≤ (A ^ 4 * 1) * rowCap t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht2 (pow_nonneg hApos.le 4)) hHnn
      _ = A ^ 4 * rowCap t := by ring
      _ ≤ A ^ 4 * power t (AndersonAC.S45.delta / 2) := by
        rw [hrc]
        exact mul_le_mul_of_nonneg_left hpow_le1 (pow_nonneg hApos.le 4)
  have hS4 : 2 * (∑ x ∈ S, ∑ i, 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
      * (((‖s.K t i x‖ ^ 2)) * ‖u x‖ ^ 2))
      ≤ (4 * (G ^ 2 + 2) ^ 2 * A ^ 4) * power t (AndersonAC.S45.delta / 2)
        * l2sq u := by
    have hinner4 : ∀ x ∈ S, (∑ i, 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
        * (((‖s.K t i x‖ ^ 2)) * ‖u x‖ ^ 2))
        ≤ (2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2)
          * ((∑ i, s.F t i x ^ 2) * ‖u x‖ ^ 2) := by
      intro x hx
      apply le_of_eq
      calc ∑ i, 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
            * (((‖s.K t i x‖ ^ 2)) * ‖u x‖ ^ 2)
          = 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
            * ((∑ i, ‖s.K t i x‖ ^ 2) * ‖u x‖ ^ 2) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
        _ = 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
            * ((∑ i, s.F t i x ^ 2) * ‖u x‖ ^ 2) := by rw [hK2F x]
    calc 2 * (∑ x ∈ S, ∑ i, 2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2
          * (((‖s.K t i x‖ ^ 2)) * ‖u x‖ ^ 2))
        ≤ 2 * (∑ x ∈ S, (2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2)
          * ((∑ i, s.F t i x ^ 2) * ‖u x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x hx => hinner4 x hx) (by norm_num)
      _ = 2 * ((2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2)
          * (∑ x ∈ S, ((∑ i, s.F t i x ^ 2) * ‖u x‖ ^ 2))) := by
          simp only [← Finset.mul_sum]
      _ ≤ 2 * ((2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2)
          * (rowCap t * l2sq u)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ x ∈ S, (∑ i, s.F t i x ^ 2) * ‖u x‖ ^ 2
              ≤ ∑ x ∈ S, rowCap t * ‖u x‖ ^ 2 :=
                Finset.sum_le_sum fun x hx =>
                  mul_le_mul_of_nonneg_right (hF4col x) (sq_nonneg _)
            _ = rowCap t * ∑ x ∈ S, ‖u x‖ ^ 2 := by
                simp only [← Finset.mul_sum]
            _ ≤ rowCap t * l2sq u := by
              have heq : l2sq u = ∑ x, ‖u x‖ ^ 2 := rfl
              rw [heq]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                  (fun x _ _ => sq_nonneg _)) hHnn
      _ ≤ (4 * (G ^ 2 + 2) ^ 2 * A ^ 4) * power t (AndersonAC.S45.delta / 2)
          * l2sq u := by
          calc 2 * ((2 * (G ^ 2 + 2) ^ 2 * (A ^ 2 * t) ^ 2)
              * (rowCap t * l2sq u))
              = (4 * (G ^ 2 + 2) ^ 2 * ((A ^ 2 * t) ^ 2 * rowCap t))
                * l2sq u := by ring
            _ ≤ (4 * (G ^ 2 + 2) ^ 2 * (A ^ 4 * power t (AndersonAC.S45.delta / 2)))
                * l2sq u :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left heH (by positivity)) (l2sq_nonneg u)
            _ = (4 * (G ^ 2 + 2) ^ 2 * A ^ 4)
                * power t (AndersonAC.S45.delta / 2) * l2sq u := by ring
  -- join the four double sums
  have hsum : (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u))
      ≤ (((16 * G ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2) * l2sq u
        + (16 * G ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2) * l2sq u)
      + (((4 * (G ^ 2 + 2) ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2)
          * l2sq u)
        + (4 * (G ^ 2 + 2) ^ 2 * A ^ 4) * power t (AndersonAC.S45.delta / 2)
          * l2sq u)) := by
    calc ∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u)
        ≤ _ := Finset.sum_le_sum fun x hx => hper x hx
      _ = _ := sum_reshuffle4 _ _ _ _ _ _
      _ ≤ _ := add_le_add (add_le_add hS1 hS2) (add_le_add hS3 hS4)
  calc (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u))
      ≤ (((16 * G ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2) * l2sq u
        + (16 * G ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2) * l2sq u)
      + (((4 * (G ^ 2 + 2) ^ 2 * A ^ 2) * power t (AndersonAC.S45.delta / 2)
          * l2sq u)
        + (4 * (G ^ 2 + 2) ^ 2 * A ^ 4) * power t (AndersonAC.S45.delta / 2)
          * l2sq u)) := hsum
    _ = (32 * G ^ 2 * A ^ 2 + 4 * (G ^ 2 + 2) ^ 2 * A ^ 2
        + 4 * (G ^ 2 + 2) ^ 2 * A ^ 4) * power t (AndersonAC.S45.delta / 2)
        * l2sq u := by ring

/-- Single (non-adjoint) square stack for the J increment. -/
theorem J_stack_one : ∀ (C : ℝ), 1 ≤ C → ∃ C₁ > 0, ∃ t0 > 0,
    ∀ (P : Type) [Fintype P] [DecidableEq P] (t : ℝ) (s : State P)
    (Λplus Wstar : Form P) (S : Finset P) (z : P → ℝ) (u : P → ℂ),
    t < t0 → Prestate t C Λplus Wstar s → (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) →
    (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u))
      ≤ C₁ * power t (AndersonAC.S45.delta / 2) * l2sq u := by
  intro C hC
  have hAnalytic : analyticPrestateHypothesis := analytic_prestate_proof
  obtain ⟨A, hApos, tA, htA, hFacts⟩ := analyticPrestate_any C hC
  obtain ⟨G, hGpos, tG, htG, hGamma⟩ :=
    gamma_norm_bound_any_of_analyticPrestate hAnalytic C hC
  refine ⟨32 * G ^ 2 * A ^ 2 + 4 * (G ^ 2 + 2) ^ 2 * A ^ 2
    + 4 * (G ^ 2 + 2) ^ 2 * A ^ 4, by positivity,
    min tA (min tG (min 1 (1 / (2 * (A ^ 2 + 1))))),
    lt_min htA (lt_min htG (lt_min one_pos (by positivity))), ?_⟩
  intro P instFP instDP t s Λplus Wstar S z u htt hs hz
  classical
  have httA : t < tA := lt_of_lt_of_le htt (min_le_left _ _)
  have httG : t < tG :=
    lt_of_lt_of_le htt (le_trans (min_le_right _ _) (min_le_left _ _))
  have htt1 : t < 1 :=
    lt_of_lt_of_le htt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (min_le_left _ _)))
  have httK : t < 1 / (2 * (A ^ 2 + 1)) :=
    lt_of_lt_of_le htt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (min_le_right _ _)))
  have hf := hFacts P t s Λplus Wstar httA hs
  have hGbound : ∀ x ∈ S, ‖gamma t s x (z x)‖ ≤ G := by
    intro x hx
    exact hGamma P t s Λplus Wstar x (z x) httG hs (hz x hx)
  exact J_stack_explicit hC hApos hGpos hs hf httK S z u hGbound

end AndersonAC.AgentS45
