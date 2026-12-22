module

public import AndersonAC.S45.JParts.Mean

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

open AndersonAC.S45

/-- Linear cell contraction through the restored row (stack half). -/
theorem Jlin_cell_bound {P : Type*} [Fintype P] [DecidableEq P]
    (h : CMat P) (x i : P) (a : ℂ) (u : P → ℂ) (G d : ℝ)
    (hG : 0 ≤ G) (ha : ‖a‖ ≤ G)
    (hxx : ‖h x x‖ ≤ d)
    (hi : i ≠ x) :
    ‖((Jmodel h x a 0) *ᵥ u) i‖ ^ 2
    ≤ 2 * G ^ 2 * (‖h i x‖ ^ 2 * ‖(h *ᵥ fun j => h i j * u j) x‖ ^ 2)
    + 2 * G ^ 2 * d ^ 2 * ((‖h i x‖ ^ 2) ^ 2 * ‖u x‖ ^ 2) := by
  classical
  have hi' : ¬ i = x := hi
  have hfactor : ((Jmodel h x a 0) *ᵥ u) i
      = a * h i x * ∑ j ∈ Finset.univ.erase x, h x j * (h i j * u j) := by
    have hmulvec : ((Jmodel h x a 0) *ᵥ u) i
        = ∑ j, Jmodel h x a 0 i j * u j := rfl
    have hzero : ∀ j ∈ (Finset.univ : Finset P), j ∉ Finset.univ.erase x →
        Jmodel h x a 0 i j * u j = 0 := by
      intro j _ hj
      have hjx : j = x := by
        by_contra hne
        exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      simp [Jmodel, hjx, hi']
    have hsub := Finset.sum_subset (Finset.erase_subset x Finset.univ)
      (fun j _ hj => hzero j (Finset.mem_univ j) hj)
    rw [hmulvec, ← hsub, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjx : j ≠ x := Finset.ne_of_mem_erase hj
    have hjx' : ¬ j = x := hjx
    simp only [Jmodel, hi', hjx', or_false, false_or, if_false]
    ring
  have herase := Finset.add_sum_erase (Finset.univ : Finset P)
    (fun j => h x j * (h i j * u j)) (Finset.mem_univ x)
  have herase' : h x x * (h i x * u x)
      + ∑ j ∈ Finset.univ.erase x, h x j * (h i j * u j)
      = ∑ j, h x j * (h i j * u j) := herase
  have hW : (h *ᵥ (fun j => h i j * u j)) x
      = ∑ j, h x j * (h i j * u j) := rfl
  have eT : (∑ j ∈ Finset.univ.erase x, h x j * (h i j * u j))
      = (h *ᵥ (fun j => h i j * u j)) x
        + (-(h x x * (h i x * u x))) := by
    linear_combination herase' - hW
  have ha2 : ‖a‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have herr : ‖-(h x x * (h i x * u x))‖ ^ 2
      ≤ d ^ 2 * (‖h i x‖ ^ 2 * ‖u x‖ ^ 2) := by
    have e1 : ‖-(h x x * (h i x * u x))‖
        = ‖h x x‖ * (‖h i x‖ * ‖u x‖) := by
      rw [norm_neg, norm_mul, norm_mul]
    have hbase : ‖h x x‖ * (‖h i x‖ * ‖u x‖)
        ≤ d * (‖h i x‖ * ‖u x‖) :=
      mul_le_mul_of_nonneg_right hxx
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hpow : (‖h x x‖ * (‖h i x‖ * ‖u x‖)) ^ 2
        ≤ (d * (‖h i x‖ * ‖u x‖)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    calc ‖-(h x x * (h i x * u x))‖ ^ 2 = (‖h x x‖ * (‖h i x‖ * ‖u x‖)) ^ 2 :=
          by rw [e1]
      _ ≤ (d * (‖h i x‖ * ‖u x‖)) ^ 2 := hpow
      _ = d ^ 2 * (‖h i x‖ ^ 2 * ‖u x‖ ^ 2) := by ring
  have hWnorm : ‖(h *ᵥ (fun j => h i j * u j)) x
      + (-(h x x * (h i x * u x)))‖ ^ 2
      ≤ 2 * ‖(h *ᵥ (fun j => h i j * u j)) x‖ ^ 2
      + 2 * (d ^ 2 * (‖h i x‖ ^ 2 * ‖u x‖ ^ 2)) := by
    calc ‖(h *ᵥ (fun j => h i j * u j)) x + (-(h x x * (h i x * u x)))‖ ^ 2
        ≤ 2 * ‖(h *ᵥ (fun j => h i j * u j)) x‖ ^ 2
          + 2 * ‖-(h x x * (h i x * u x))‖ ^ 2 :=
            complex_norm_add_sq_le _ _
      _ ≤ 2 * ‖(h *ᵥ (fun j => h i j * u j)) x‖ ^ 2
          + 2 * (d ^ 2 * (‖h i x‖ ^ 2 * ‖u x‖ ^ 2)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (by norm_num))
  have enorm : ‖a * h i x
      * (∑ j ∈ Finset.univ.erase x, h x j * (h i j * u j))‖ ^ 2
      = ‖a‖ ^ 2 * ‖h i x‖ ^ 2
        * ‖∑ j ∈ Finset.univ.erase x, h x j * (h i j * u j)‖ ^ 2 := by
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
  rw [hfactor, enorm, eT]
  calc ‖a‖ ^ 2 * ‖h i x‖ ^ 2
        * ‖(h *ᵥ (fun j => h i j * u j)) x + (-(h x x * (h i x * u x)))‖ ^ 2
      ≤ (G ^ 2 * ‖h i x‖ ^ 2)
        * (2 * ‖(h *ᵥ (fun j => h i j * u j)) x‖ ^ 2
          + 2 * (d ^ 2 * (‖h i x‖ ^ 2 * ‖u x‖ ^ 2))) :=
        mul_le_mul (mul_le_mul ha2 le_rfl (sq_nonneg _) (pow_nonneg hG 2))
          hWnorm (sq_nonneg _) (mul_nonneg (pow_nonneg hG 2) (sq_nonneg _))
    _ = 2 * G ^ 2 * (‖h i x‖ ^ 2 * ‖(h *ᵥ fun j => h i j * u j) x‖ ^ 2)
        + 2 * G ^ 2 * d ^ 2 * ((‖h i x‖ ^ 2) ^ 2 * ‖u x‖ ^ 2) := by ring

/-- Quadratic cell contraction through the restored row (stack half). -/
theorem Jquad_cell_bound {P : Type*} [Fintype P] [DecidableEq P]
    (h K : CMat P) (x i : P) (b : ℂ) (u : P → ℂ) (Q e : ℝ)
    (hQ : 0 ≤ Q) (hb : ‖b‖ ≤ Q)
    (hK : ∀ p q, K p q = h p q ^ 2)
    (hKxx : ‖K x x‖ ≤ e)
    (hi : i ≠ x) :
    ‖((Jmodel h x 0 b) *ᵥ u) i‖ ^ 2
    ≤ 2 * Q ^ 2 * (‖K i x‖ ^ 2 * ‖(K *ᵥ u) x‖ ^ 2)
    + 2 * Q ^ 2 * e ^ 2 * (‖K i x‖ ^ 2 * ‖u x‖ ^ 2) := by
  classical
  have hi' : ¬ i = x := hi
  have hfactor : ((Jmodel h x 0 b) *ᵥ u) i
      = b * K i x * ∑ j ∈ Finset.univ.erase x, K x j * u j := by
    have hmulvec : ((Jmodel h x 0 b) *ᵥ u) i
        = ∑ j, Jmodel h x 0 b i j * u j := rfl
    have hzero : ∀ j ∈ (Finset.univ : Finset P), j ∉ Finset.univ.erase x →
        Jmodel h x 0 b i j * u j = 0 := by
      intro j _ hj
      have hjx : j = x := by
        by_contra hne
        exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      simp [Jmodel, hjx, hi']
    have hsub := Finset.sum_subset (Finset.erase_subset x Finset.univ)
      (fun j _ hj => hzero j (Finset.mem_univ j) hj)
    rw [hmulvec, ← hsub, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjx : j ≠ x := Finset.ne_of_mem_erase hj
    have hjx' : ¬ j = x := hjx
    simp only [Jmodel, hi', hjx', or_false, false_or, if_false]
    rw [hK i x, hK x j]
    ring
  have herase := Finset.add_sum_erase (Finset.univ : Finset P)
    (fun j => K x j * u j) (Finset.mem_univ x)
  have herase' : K x x * u x
      + ∑ j ∈ Finset.univ.erase x, K x j * u j
      = ∑ j, K x j * u j := herase
  have hW : (K *ᵥ u) x = ∑ j, K x j * u j := rfl
  have eT : (∑ j ∈ Finset.univ.erase x, K x j * u j)
      = (K *ᵥ u) x + (-(K x x * u x)) := by
    linear_combination herase' - hW
  have hb2 : ‖b‖ ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have herr : ‖-(K x x * u x)‖ ^ 2 ≤ e ^ 2 * ‖u x‖ ^ 2 := by
    have e1 : ‖-(K x x * u x)‖ = ‖K x x‖ * ‖u x‖ := by
      rw [norm_neg, norm_mul]
    have hbase : ‖K x x‖ * ‖u x‖ ≤ e * ‖u x‖ :=
      mul_le_mul_of_nonneg_right hKxx (norm_nonneg _)
    have hpow : (‖K x x‖ * ‖u x‖) ^ 2 ≤ (e * ‖u x‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbase 2
    calc ‖-(K x x * u x)‖ ^ 2 = (‖K x x‖ * ‖u x‖) ^ 2 := by rw [e1]
      _ ≤ (e * ‖u x‖) ^ 2 := hpow
      _ = e ^ 2 * ‖u x‖ ^ 2 := by ring
  have hWnorm : ‖(K *ᵥ u) x + (-(K x x * u x))‖ ^ 2
      ≤ 2 * ‖(K *ᵥ u) x‖ ^ 2 + 2 * (e ^ 2 * ‖u x‖ ^ 2) := by
    calc ‖(K *ᵥ u) x + (-(K x x * u x))‖ ^ 2
        ≤ 2 * ‖(K *ᵥ u) x‖ ^ 2 + 2 * ‖-(K x x * u x)‖ ^ 2 :=
            complex_norm_add_sq_le _ _
      _ ≤ 2 * ‖(K *ᵥ u) x‖ ^ 2 + 2 * (e ^ 2 * ‖u x‖ ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (by norm_num))
  have enorm : ‖b * K i x
      * (∑ j ∈ Finset.univ.erase x, K x j * u j)‖ ^ 2
      = ‖b‖ ^ 2 * ‖K i x‖ ^ 2
        * ‖∑ j ∈ Finset.univ.erase x, K x j * u j‖ ^ 2 := by
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
  rw [hfactor, enorm, eT]
  calc ‖b‖ ^ 2 * ‖K i x‖ ^ 2
        * ‖(K *ᵥ u) x + (-(K x x * u x))‖ ^ 2
      ≤ (Q ^ 2 * ‖K i x‖ ^ 2)
        * (2 * ‖(K *ᵥ u) x‖ ^ 2 + 2 * (e ^ 2 * ‖u x‖ ^ 2)) :=
        mul_le_mul (mul_le_mul hb2 le_rfl (sq_nonneg _) (pow_nonneg hQ 2))
          hWnorm (sq_nonneg _) (mul_nonneg (pow_nonneg hQ 2) (sq_nonneg _))
    _ = 2 * Q ^ 2 * (‖K i x‖ ^ 2 * ‖(K *ᵥ u) x‖ ^ 2)
        + 2 * Q ^ 2 * e ^ 2 * (‖K i x‖ ^ 2 * ‖u x‖ ^ 2) := by ring

/-- `l2sq` is nonnegative. -/
theorem l2sq_nonneg {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜] (f : P → 𝕜) :
    0 ≤ l2sq f := by
  unfold l2sq
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Triangle-splitting for `l2sq` over `ℂ`. -/
theorem l2sq_add_le {P : Type*} [Fintype P] (f g : P → ℂ) :
    l2sq (f + g) ≤ 2 * l2sq f + 2 * l2sq g := by
  simp only [l2sq, Pi.add_apply]
  calc ∑ i, ‖f i + g i‖ ^ 2
      ≤ ∑ i, (2 * ‖f i‖ ^ 2 + 2 * ‖g i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => complex_norm_add_sq_le _ _
    _ = 2 * (∑ i, ‖f i‖ ^ 2) + 2 * (∑ i, ‖g i‖ ^ 2) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- The padded increment vanishes at its pivot row. -/
theorem Jmodel_pivot_zero {P : Type*} [Fintype P] [DecidableEq P]
    (h : CMat P) (x : P) (a b : ℂ) (u : P → ℂ) :
    ((Jmodel h x a b) *ᵥ u) x = 0 := by
  show (∑ j, Jmodel h x a b x j * u j) = 0
  apply Finset.sum_eq_zero
  intro j _
  simp [Jmodel]

/-- The model splits into linear and quadratic parts. -/
theorem Jmodel_split {P : Type*} [DecidableEq P]
    (h : CMat P) (x : P) (a b : ℂ) :
    Jmodel h x a b = Jmodel h x a 0 + Jmodel h x 0 b := by
  rw [Jmodel_decompose h x a b, Jmodel_decompose h x a 0,
    Jmodel_decompose h x 0 b]
  simp

/-- Reshuffling of double sums with constant factors (opaque summands). -/
theorem sum_reshuffle4 {P Q : Type*} (S : Finset P) (T : Finset Q)
    (a b c d : P → Q → ℝ) :
    (∑ x ∈ S, (2 * (∑ i ∈ T, (a x i + b x i))
      + 2 * (∑ i ∈ T, (c x i + d x i))))
    = ((2 * (∑ x ∈ S, ∑ i ∈ T, a x i) + 2 * (∑ x ∈ S, ∑ i ∈ T, b x i))
      + (2 * (∑ x ∈ S, ∑ i ∈ T, c x i) + 2 * (∑ x ∈ S, ∑ i ∈ T, d x i))) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]

end AndersonAC.AgentS45
