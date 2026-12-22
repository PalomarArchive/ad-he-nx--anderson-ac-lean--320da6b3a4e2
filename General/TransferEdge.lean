module

public import General.TransferMatrix

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu, LocalTransferProof and LocalTransferLProof,
   Apache 2.0. This variant works on arbitrary finite index types and
   concludes the four ambient estimates, with no reserve requirement. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve
open Matrix AndersonAC.S45
open scoped Matrix.Norms.L2Operator BigOperators

theorem real_sq_norm_mulVec_le {P : Type*} [Fintype P] [DecidableEq P]
    (M : RMat P) (x : P → ℝ) :
    (∑ i, ‖(M *ᵥ x) i‖ ^ 2) ≤ ‖M‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M ((WithLp.equiv 2 (P → ℝ)).symm x)
  have e1 : ∀ y : P → ℝ, ‖(WithLp.equiv 2 (P → ℝ)).symm y‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have h2 : ‖(WithLp.equiv 2 (P → ℝ)).symm (M *ᵥ x)‖ ≤
      ‖M‖ * ‖(WithLp.equiv 2 (P → ℝ)).symm x‖ := by
    simpa using h
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, e1, e1] at h3
  exact h3

theorem qform_abs_le_opNorm {P : Type*} [Fintype P] [DecidableEq P]
    (M : RMat P) (x : P → ℝ) : |qform M x| ≤ ‖M‖ * l2sq x := by
  have hx : 0 ≤ l2sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (M *ᵥ x)
  have hcs : (qform M x) ^ 2 ≤ l2sq x * l2sq (M *ᵥ x) := by
    simpa [qform, l2sq, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using hcs0
  have hm := real_sq_norm_mulVec_le M x
  have hsq : (qform M x) ^ 2 ≤ ‖M‖ ^ 2 * (l2sq x) ^ 2 := by
    calc (qform M x) ^ 2 ≤ l2sq x * l2sq (M *ᵥ x) := hcs
      _ ≤ l2sq x * (‖M‖ ^ 2 * l2sq x) := mul_le_mul_of_nonneg_left hm hx
      _ = ‖M‖ ^ 2 * (l2sq x) ^ 2 := by ring
  have hn : 0 ≤ ‖M‖ * l2sq x := mul_nonneg (norm_nonneg _) hx
  have ha : |qform M x| ^ 2 = (qform M x) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (|qform M x| - ‖M‖ * l2sq x)]

theorem qform_pullback {P H : Type*} [Fintype P] [Fintype H]
    (B : Matrix P H ℝ) (L : RMat P) (w : H → ℝ) :
    qform (pullback B L) w = qform L (B *ᵥ w) := by
  change dotProduct w ((Bᵀ * L * B) *ᵥ w) = dotProduct (B *ᵥ w) (L *ᵥ (B *ᵥ w))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  simp [Matrix.vecMul_transpose]

theorem qform_shift_of_row_sum {P : Type*} [Fintype P] [DecidableEq P]
    (M : RMat P) (hM : M.IsSymm) (hrow : ∀ i, ∑ j, M i j = 0)
    (f : P → ℝ) (a : ℝ) :
    qform M (fun i => f i + a) = qform M f := by
  have hcol : ∀ j, ∑ i, M i j = 0 := by
    intro j
    calc ∑ i, M i j = ∑ i, M j i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := congrFun (congrFun hM i) j
          simpa [Matrix.transpose_apply] using h.symm
      _ = 0 := hrow j
  have hMv : M *ᵥ (fun i => f i + a) = M *ᵥ f := by
    funext i
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ j, M i j * (f j + a) = ∑ j, (M i j * f j + M i j * a) := by
          congr 1
          funext j
          ring
      _ = ∑ j, M i j * f j + a * ∑ j, M i j := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          ring
      _ = ∑ j, M i j * f j := by rw [hrow i, mul_zero, add_zero]
  have hsum : ∑ i, (M *ᵥ f) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, M i j * f j = ∑ j, (∑ i, M i j) * f j := by
          congr 1
          funext j
          rw [Finset.sum_mul]
      _ = 0 := by simp [hcol]
  unfold qform
  rw [hMv]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]

theorem qform_laplacian_sub_const {P : Type*} [Fintype P] [DecidableEq P]
    (edge : RMat P) (hedge : edge.IsSymm) (f : P → ℝ) (a : ℝ) :
    qform (laplacian edge) (fun i => f i - a) = qform (laplacian edge) f := by
  simpa [sub_eq_add_neg] using qform_laplacian_shift edge hedge f (-a)

theorem qform_eq_neg_half_diff_sum {P : Type*} [Fintype P] [DecidableEq P]
    (M : RMat P) (hM : M.IsSymm) (hrow : ∀ i, ∑ j, M i j = 0) (f : P → ℝ) :
    qform M f = -(1 / 2 : ℝ) * ∑ i, ∑ j, M i j * (f i - f j) ^ 2 := by
  classical
  have hcol : ∀ j, ∑ i, M i j = 0 := by
    intro j
    calc ∑ i, M i j = ∑ i, M j i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := congrFun (congrFun hM i) j
          simpa [Matrix.transpose_apply] using h.symm
      _ = 0 := hrow j
  have hA : ∑ i, ∑ j, M i j * (f i) ^ 2 = ∑ i, (f i) ^ 2 * ∑ j, M i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j, M i j * (f i) ^ 2 = (∑ j, M i j) * (f i) ^ 2 := by rw [Finset.sum_mul]
      _ = (f i) ^ 2 * ∑ j, M i j := by ring
  have hC : ∑ i, ∑ j, M i j * (f j) ^ 2 = ∑ j, (f j) ^ 2 * ∑ i, M i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i, M i j * (f j) ^ 2 = (∑ i, M i j) * (f j) ^ 2 := by rw [Finset.sum_mul]
      _ = (f j) ^ 2 * ∑ i, M i j := by ring
  have hcross : ∑ i, ∑ j, M i j * f i * f j = qform M f := by
    unfold qform
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j, M i j * f i * f j = ∑ j, (M i j * f j) * f i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = (∑ j, M i j * f j) * f i := by rw [Finset.sum_mul]
      _ = f i * ∑ j, M i j * f j := by ring
  have hlin :
      (∑ i, ∑ j, M i j * (f i - f j) ^ 2) =
        (∑ i, ∑ j, M i j * (f i) ^ 2) -
          2 * (∑ i, ∑ j, M i j * f i * f j) +
          (∑ i, ∑ j, M i j * (f j) ^ 2) := by
    calc
      _ = ∑ i, ∑ j,
            (M i j * (f i) ^ 2 - 2 * (M i j * f i * f j) + M i j * (f j) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
      _ = ∑ i, ((∑ j, M i j * (f i) ^ 2) -
            2 * (∑ j, M i j * f i * f j) + (∑ j, M i j * (f j) ^ 2)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by
              simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hA, hcross, hC] at hlin
  simp only [hrow, hcol, mul_zero, Finset.sum_const_zero, zero_sub] at hlin
  nlinarith [hlin]

theorem qform_sum {P T : Type*} [Fintype P] [Fintype T] [DecidableEq P]
    (M : T → RMat P) (f : P → ℝ) :
    qform (∑ t, M t) f = ∑ t, qform (M t) f := by
  classical
  simp only [qform, Matrix.mulVec, dotProduct, Matrix.sum_apply]
  have hInner (i : P) :
      ∑ j, (∑ t, M t i j) * f j = ∑ t, ∑ j, M t i j * f j := by
    calc
      ∑ j, (∑ t, M t i j) * f j = ∑ j, ∑ t, M t i j * f j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
      _ = ∑ t, ∑ j, M t i j * f j := Finset.sum_comm
  calc
    _ = ∑ i, f i * ∑ t, ∑ j, M t i j * f j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hInner]
    _ = ∑ i, ∑ t, f i * ∑ j, M t i j * f j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    _ = ∑ t, ∑ i, f i * ∑ j, M t i j * f j := Finset.sum_comm

theorem qform_finset_sum {P : Type*} [Fintype P] [DecidableEq P]
    (K : Finset ℕ) (M : ℕ → RMat P) (f : P → ℝ) :
    qform (∑ k ∈ K, M k) f = ∑ k ∈ K, qform (M k) f := by
  classical
  calc
    qform (∑ k ∈ K, M k) f = qform (∑ k : K, M k.1) f := by
      congr 1
      exact (Finset.sum_coe_sort K M).symm
    _ = ∑ k : K, qform (M k.1) f := qform_sum (fun k : K => M k.1) f
    _ = ∑ k ∈ K, qform (M k) f := Finset.sum_coe_sort K (fun k => qform (M k) f)

theorem qform_difference_abs_le_masked {P : Type*} [Fintype P] [DecidableEq P]
    (M : RMat P) (hM : M.IsSymm) (hrow : ∀ i, ∑ j, M i j = 0)
    (f g : P → ℝ) (S : Finset P)
    (hagree : ∀ i ∈ S, ∀ j ∈ S, f i - f j = g i - g j) :
    |qform M f - qform M g| ≤ (1 / 2 : ℝ) *
      ∑ i, ∑ j, if i ∈ S ∧ j ∈ S then 0 else
        |M i j| * ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by
  have hform : qform M f - qform M g = -(1 / 2 : ℝ) *
      ∑ i, ∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2) := by
    have hsum :
        (∑ i, ∑ j, M i j * (f i - f j) ^ 2) -
            (∑ i, ∑ j, M i j * (g i - g j) ^ 2) =
          ∑ i, ∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [qform_eq_neg_half_diff_sum M hM hrow f, qform_eq_neg_half_diff_sum M hM hrow g]
    rw [← hsum]
    ring
  have hsum :
      |∑ i, ∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)| ≤
        ∑ i, ∑ j, if i ∈ S ∧ j ∈ S then 0 else
          |M i j| * ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by
    calc
          |∑ i, ∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)|
          ≤ ∑ i, |∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)| := by
            calc
              |∑ i, ∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)| =
                  ‖∑ i, ∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)‖ := by
                    rw [Real.norm_eq_abs]
              _ ≤ ∑ i, ‖∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)‖ := norm_sum_le _ _
              _ = ∑ i, |∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)| := by
                    simp [Real.norm_eq_abs]
      _ ≤ ∑ i, ∑ j, if i ∈ S ∧ j ∈ S then 0 else
            |M i j| * ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc
            |∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)|
                ≤ ∑ j, |M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)| := by
                  calc
                    |∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)| =
                        ‖∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)‖ := by
                          rw [Real.norm_eq_abs]
                    _ ≤ ∑ j, ‖M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)‖ := norm_sum_le _ _
                    _ = ∑ j, |M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)| := by
                          simp [Real.norm_eq_abs]
            _ ≤ ∑ j, if i ∈ S ∧ j ∈ S then 0 else
                  |M i j| * ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by
                refine Finset.sum_le_sum fun j _ => ?_
                by_cases hp : i ∈ S ∧ j ∈ S
                · have hd := hagree i hp.1 j hp.2
                  simp [hp, hd]
                · simp only [if_neg hp]
                  calc
                    |M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)| =
                        |M i j| * |(f i - f j) ^ 2 - (g i - g j) ^ 2| := abs_mul _ _
                    _ ≤ |M i j| * (|(f i - f j) ^ 2| + |(g i - g j) ^ 2|) :=
                      mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
                    _ = |M i j| * ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by
                      rw [abs_of_nonneg (sq_nonneg (f i - f j)),
                        abs_of_nonneg (sq_nonneg (g i - g j))]
  calc
    |qform M f - qform M g| = (1 / 2 : ℝ) *
        |∑ i, ∑ j, M i j * ((f i - f j) ^ 2 - (g i - g j) ^ 2)| := by
          rw [hform, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)

theorem exp_buffer_factor {P : Type*} [Fintype P] {d : ℕ} {C : ℝ}
    (dist : P → P → ℝ) (shell : ShellBounds (P := P) d C dist)
    (u R : ℝ) (hu : 0 < u) (i j x : P)
    (hbuf : R ≤ dist i x + dist j x) :
    Real.exp (-(2 * u) * (dist i x + dist j x)) ≤
      Real.exp (-u * R) * Real.exp (-(u / 2) * dist i j) *
        Real.exp (-(u / 2) * dist i x) := by
  have htri : dist i j ≤ dist i x + dist j x := by
    calc dist i j ≤ dist i x + dist x j := shell.triangle i x j
      _ = dist i x + dist j x := congrArg (fun y => dist i x + y) (shell.symmetric x j)
  have hix : 0 ≤ dist i x := shell.nonneg i x
  have hixle : dist i x ≤ dist i x + dist j x := by linarith [shell.nonneg j x]
  have hexponent : -(2 * u) * (dist i x + dist j x) ≤
      -u * R - (u / 2) * dist i j - (u / 2) * dist i x := by
    have hR := mul_le_mul_of_nonneg_left hbuf (le_of_lt hu)
    have hD := mul_le_mul_of_nonneg_left htri (le_of_lt (by positivity : 0 < u / 2))
    have hI := mul_le_mul_of_nonneg_left hixle (le_of_lt (by positivity : 0 < u / 2))
    have huv : u = 2 * (u / 2) := by ring
    nlinarith
  calc
    Real.exp (-(2 * u) * (dist i x + dist j x)) ≤
        Real.exp (-u * R - (u / 2) * dist i j - (u / 2) * dist i x) :=
      Real.exp_le_exp.mpr hexponent
    _ = Real.exp (-u * R) * Real.exp (-(u / 2) * dist i j) *
        Real.exp (-(u / 2) * dist i x) := by
      rw [show -u * R - (u / 2) * dist i j - (u / 2) * dist i x =
        (-u * R - (u / 2) * dist i j) + (-(u / 2) * dist i x) by ring,
        Real.exp_add]
      rw [show -u * R - (u / 2) * dist i j =
        (-u * R) + (-(u / 2) * dist i j) by ring, Real.exp_add]

theorem step_tail_weighted {P : Type*} [Fintype P] [DecidableEq P]
    {d : ℕ} {C : ℝ} (dist : P → P → ℝ) (shell : ShellBounds d C dist)
    (M : RMat P) (hM : M.IsSymm) (hrow : ∀ i, ∑ j, M i j = 0)
    (f g : P → ℝ) (S : Finset P)
    (hagree : ∀ i ∈ S, ∀ j ∈ S, f i - f j = g i - g j)
    (A u R : ℝ) (hA : 0 ≤ A) (hu : 0 < u) (x : P)
    (hbuf : ∀ i j, (i ∉ S ∨ j ∉ S) → R ≤ dist i x + dist j x)
    (htail : ∀ i j, i ≠ j → |M i j| ≤ A *
      Real.exp (-(2 * u) * (dist i x + dist j x))) :
    |qform M f - qform M g| ≤ A * Real.exp (-u * R) *
      ((1 / 2 : ℝ) * ∑ i, ∑ j,
        Real.exp (-(u / 2) * dist i j) * Real.exp (-(u / 2) * dist i x) *
          ((f i - f j) ^ 2 + (g i - g j) ^ 2)) := by
  have hpoint (i j : P) :
      (if i ∈ S ∧ j ∈ S then 0 else |M i j| *
        ((f i - f j) ^ 2 + (g i - g j) ^ 2)) ≤
      A * Real.exp (-u * R) * Real.exp (-(u / 2) * dist i j) *
        Real.exp (-(u / 2) * dist i x) *
        ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [hi, hj]
        positivity
      · have hsep : R ≤ dist i x + dist j x := hbuf i j (Or.inr hj)
        by_cases hij : i = j
        · subst j
          exact False.elim (hj hi)
        · have ht := htail i j hij
          have he := exp_buffer_factor dist shell u R hu i j x hsep
          have hD : 0 ≤ (f i - f j) ^ 2 + (g i - g j) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hnot : ¬ (i ∈ S ∧ j ∈ S) := fun hp => hj hp.2
          rw [if_neg hnot]
          calc
            |M i j| * ((f i - f j) ^ 2 + (g i - g j) ^ 2) ≤
                (A * Real.exp (-(2 * u) * (dist i x + dist j x))) *
                  ((f i - f j) ^ 2 + (g i - g j) ^ 2) :=
              mul_le_mul_of_nonneg_right ht hD
            _ ≤ (A * (Real.exp (-u * R) * Real.exp (-(u / 2) * dist i j) *
                  Real.exp (-(u / 2) * dist i x))) *
                  ((f i - f j) ^ 2 + (g i - g j) ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left he hA) hD
            _ = _ := by ring
    · have hsep : R ≤ dist i x + dist j x := hbuf i j (Or.inl hi)
      by_cases hij : i = j
      · subst j
        simp
      · have ht := htail i j hij
        have he := exp_buffer_factor dist shell u R hu i j x hsep
        have hD : 0 ≤ (f i - f j) ^ 2 + (g i - g j) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hnot : ¬ (i ∈ S ∧ j ∈ S) := fun hp => hi hp.1
        rw [if_neg hnot]
        calc
          |M i j| * ((f i - f j) ^ 2 + (g i - g j) ^ 2) ≤
              (A * Real.exp (-(2 * u) * (dist i x + dist j x))) *
                ((f i - f j) ^ 2 + (g i - g j) ^ 2) :=
            mul_le_mul_of_nonneg_right ht hD
          _ ≤ (A * (Real.exp (-u * R) * Real.exp (-(u / 2) * dist i j) *
                Real.exp (-(u / 2) * dist i x))) *
                ((f i - f j) ^ 2 + (g i - g j) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left he hA) hD
          _ = _ := by ring
  have hsum :
      (∑ i : P, ∑ j : P, (if i ∈ S ∧ j ∈ S then (0 : ℝ) else |M i j| *
          ((f i - f j) ^ 2 + (g i - g j) ^ 2))) ≤
        A * Real.exp (-u * R) * ∑ i : P, ∑ j : P,
          Real.exp (-(u / 2) * dist i j) * Real.exp (-(u / 2) * dist i x) *
            ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by
    calc
      _ ≤ ∑ i, ∑ j, A * Real.exp (-u * R) * Real.exp (-(u / 2) * dist i j) *
          Real.exp (-(u / 2) * dist i x) *
          ((f i - f j) ^ 2 + (g i - g j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
      _ = _ := by
        have hfactor : ∀ i j,
            A * Real.exp (-u * R) * Real.exp (-(u / 2) * dist i j) *
                Real.exp (-(u / 2) * dist i x) *
                ((f i - f j) ^ 2 + (g i - g j) ^ 2) =
              (A * Real.exp (-u * R)) *
                (Real.exp (-(u / 2) * dist i j) * Real.exp (-(u / 2) * dist i x) *
                  ((f i - f j) ^ 2 + (g i - g j) ^ 2)) := by
          intro i j
          ring
        simp_rw [hfactor]
        calc
          ∑ i, ∑ j, (A * Real.exp (-u * R)) *
              (Real.exp (-(u / 2) * dist i j) * Real.exp (-(u / 2) * dist i x) *
                ((f i - f j) ^ 2 + (g i - g j) ^ 2)) =
              ∑ i, (A * Real.exp (-u * R)) * ∑ j,
                Real.exp (-(u / 2) * dist i j) * Real.exp (-(u / 2) * dist i x) *
                  ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
          _ = A * Real.exp (-u * R) * ∑ i, ∑ j,
              Real.exp (-(u / 2) * dist i j) * Real.exp (-(u / 2) * dist i x) *
                ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by rw [← Finset.mul_sum]
  calc
    |qform M f - qform M g| ≤ (1 / 2 : ℝ) *
        ∑ i, ∑ j, if i ∈ S ∧ j ∈ S then 0 else |M i j| *
          ((f i - f j) ^ 2 + (g i - g j) ^ 2) :=
      qform_difference_abs_le_masked M hM hrow f g S hagree
    _ ≤ (1 / 2 : ℝ) * (A * Real.exp (-u * R) * ∑ i, ∑ j,
          Real.exp (-(u / 2) * dist i j) * Real.exp (-(u / 2) * dist i x) *
            ((f i - f j) ^ 2 + (g i - g j) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by ring


end AndersonAC.AgentS45.NoReserve
