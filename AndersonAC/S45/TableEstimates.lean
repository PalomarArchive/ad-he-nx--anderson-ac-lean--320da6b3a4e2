module

-- Adapted from JoinsProof by Yao Xu. The tables for each family are separate from reindexing.
public import AndersonAC.S45.TableGram

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

namespace AndersonAC.AgentS45

open AndersonAC.S45

/-- The two matrix square stacks and the single-jump bound from the J estimate. -/
theorem j_table_estimates {P : Type} [Fintype P] [DecidableEq P]
    (t scalarC K : ℝ) (s : State P) (S : Finset P)
    (ht : 0 < t) (hscalarC : 0 ≤ scalarC) (hK : 0 ≤ K)
    (hstack : ∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ scalarC * Real.sqrt t) →
      ∀ u : P → ℂ,
        (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u)) +
        (∑ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u)) ≤
          K * power t (delta / 2) * l2sq u) :
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ scalarC * Real.sqrt t) →
      (∑ x ∈ S, Jinc t s x (z x) * (Jinc t s x (z x))ᴴ) ≤
        (K * power t (delta / 2)) • (1 : CMat P) ∧
      (∑ x ∈ S, (Jinc t s x (z x))ᴴ * Jinc t s x (z x)) ≤
        (K * power t (delta / 2)) • (1 : CMat P)) ∧
    (∀ x ∈ S, ∀ z, |z| ≤ scalarC * Real.sqrt t →
      ‖Jinc t s x z‖ ≤ (Real.sqrt K + 1) * power t (delta / 4)) := by
  let R := K * power t (delta / 2)
  have hhalf : 0 ≤ power t (delta / 4) := (Real.rpow_pos_of_pos ht _).le
  have hpow : power t (delta / 2) = power t (delta / 4) ^ 2 := by
    have h := table_power_half_sq (t := t) (e := delta / 2) ht
    have he : (delta / 2) / 2 = delta / 4 := by ring
    rw [he] at h
    exact h
  have hR : 0 ≤ R := mul_nonneg hK (Real.rpow_nonneg ht.le _)
  have hlsq_nonneg (u : P → ℂ) : 0 ≤ l2sq u :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hfirst (z : P → ℝ) (hz : ∀ x ∈ S, |z x| ≤ scalarC * Real.sqrt t)
      (u : P → ℂ) :
      (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u)) ≤ R * l2sq u := by
    have hsecond : 0 ≤ ∑ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u) :=
      Finset.sum_nonneg fun x _ => hlsq_nonneg _
    have h := hstack z hz u
    dsimp [R]
    linarith
  have hsecond (z : P → ℝ) (hz : ∀ x ∈ S, |z x| ≤ scalarC * Real.sqrt t)
      (u : P → ℂ) :
      (∑ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u)) ≤ R * l2sq u := by
    have hfirstNonneg : 0 ≤ ∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u) :=
      Finset.sum_nonneg fun x _ => hlsq_nonneg _
    have h := hstack z hz u
    dsimp [R]
    linarith
  constructor
  · intro z hz
    constructor
    · have h := table_gram_sum_le S (fun x => (Jinc t s x (z x))ᴴ) R
          (fun u => hsecond z hz u)
      simpa [R] using h
    · exact table_gram_sum_le S (fun x => Jinc t s x (z x)) R (fun u => hfirst z hz u)
  · intro x hx z hz
    let zs : P → ℝ := fun y => if y = x then z else 0
    have hzs : ∀ y ∈ S, |zs y| ≤ scalarC * Real.sqrt t := by
      intro y hy
      by_cases hxy : y = x
      · subst y
        simpa [zs] using hz
      · simp [zs, hxy]
        exact mul_nonneg hscalarC (Real.sqrt_nonneg _)
    have hsingle : ∀ u : P → ℂ,
        l2sq (Jinc t s x z *ᵥ u) ≤ R * l2sq u := by
      intro u
      have hsingle' : l2sq (Jinc t s x (zs x) *ᵥ u) ≤
          ∑ y ∈ S, l2sq (Jinc t s y (zs y) *ᵥ u) :=
        Finset.single_le_sum (f := fun y => l2sq (Jinc t s y (zs y) *ᵥ u))
          (fun y hy => hlsq_nonneg _) hx
      have hsum := hfirst zs hzs u
      simpa [zs] using hsingle'.trans hsum
    have hnorm := table_l2OperatorNorm_le (Jinc t s x z) R hR hsingle
    have hcoef : K ≤ (Real.sqrt K + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt hK, Real.sqrt_nonneg K]
    have hlarge : R ≤ ((Real.sqrt K + 1) * power t (delta / 4)) ^ 2 := by
      dsimp [R]
      calc
        K * power t (delta / 2) = K * power t (delta / 4) ^ 2 := by rw [hpow]
        _ ≤ (Real.sqrt K + 1) ^ 2 * power t (delta / 4) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = ((Real.sqrt K + 1) * power t (delta / 4)) ^ 2 := by ring
    have htarget_nonneg : 0 ≤ (Real.sqrt K + 1) * power t (delta / 4) :=
      mul_nonneg (by positivity) hhalf
    have hroot : Real.sqrt R ≤ (Real.sqrt K + 1) * power t (delta / 4) := by
      apply le_of_sq_le_sq ?_ htarget_nonneg
      rw [Real.sq_sqrt hR]
      exact hlarge
    exact hnorm.trans hroot

private theorem rowCap_pos {t : ℝ} (ht : 0 < t) : 0 < rowCap t :=
  Real.rpow_pos_of_pos ht _

/-- Normalize the fourth-power estimates by their row scale. -/
theorem normalized_row_estimates {P Ω : Type} [Fintype P] [DecidableEq P]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t scalarC K : ℝ) (s : State P) (S cols : Finset P) (ξ : P → Ω → ℝ)
    (ht : 0 < t) (hK : 0 ≤ K)
    (hmean : ∀ i, |∑ x ∈ S, ∫ ω, fourthProxy t s cols i x (ξ x ω) ∂μ| ≤
      K * power t kappa * rowCap t)
    (hsquare : ∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ scalarC * Real.sqrt t) → ∀ i,
      (∑ x ∈ S, |fourthProxy t s cols i x (z x)|^2) ≤
        K * power t kappa * rowCap t ^ 2) :
    (∀ i, |∑ x ∈ S, ∫ ω,
      fourthProxy t s cols i x (ξ x ω) / rowCap t ∂μ| ≤
        (K + 1) * power t kappa) ∧
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ scalarC * Real.sqrt t) → ∀ i,
      (∑ x ∈ S, |fourthProxy t s cols i x (z x) / rowCap t|^2) ≤
        (K + 1) * power t kappa) ∧
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ scalarC * Real.sqrt t) → ∀ i x,
      x ∈ S → |fourthProxy t s cols i x (z x) / rowCap t| ≤
        (K + 1) * power t (kappa / 2)) := by
  let H := rowCap t
  have hH : 0 < H := rowCap_pos ht
  have hH2 : 0 < H ^ 2 := sq_pos_of_pos hH
  have hpw : 0 ≤ power t kappa := (Real.rpow_pos_of_pos ht _).le
  constructor
  · intro i
    have hsum := hmean i
    have hscale :
        (∑ x ∈ S, ∫ ω, fourthProxy t s cols i x (ξ x ω) / H ∂μ) =
          (∑ x ∈ S, ∫ ω, fourthProxy t s cols i x (ξ x ω) ∂μ) / H := by
      simp_rw [integral_div]
      rw [Finset.sum_div]
    rw [hscale, abs_div, abs_of_pos hH]
    have hdiv := div_le_div_of_nonneg_right hsum hH.le
    have hcancel :
        (K * power t kappa * H) / H = K * power t kappa := by
      field_simp [ne_of_gt hH]
    rw [hcancel] at hdiv
    calc
      |∑ x ∈ S, ∫ ω, fourthProxy t s cols i x (ξ x ω) ∂μ| / H ≤
          K * power t kappa := hdiv
      _ ≤ (K + 1) * power t kappa := by
          nlinarith [hpw]
  · constructor
    · intro z hz i
      have hsum := hsquare z hz i
      have hscale :
          (∑ x ∈ S, |fourthProxy t s cols i x (z x) / H|^2) =
            (∑ x ∈ S, |fourthProxy t s cols i x (z x)|^2) / H ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x hx
        rw [abs_div, abs_of_pos hH, div_pow]
      rw [hscale]
      have hdiv := div_le_div_of_nonneg_right hsum hH2.le
      have hcancel :
          (K * power t kappa * H ^ 2) / H ^ 2 = K * power t kappa := by
        field_simp [ne_of_gt hH]
      rw [hcancel] at hdiv
      calc
        (∑ x ∈ S, |fourthProxy t s cols i x (z x)|^2) / H ^ 2 ≤
            K * power t kappa := hdiv
        _ ≤ (K + 1) * power t kappa := by
            nlinarith [hpw]
    · intro z hz i x hx
      have hsum := hsquare z hz i
      have hsingle : |fourthProxy t s cols i x (z x)| ^ 2 ≤
          ∑ y ∈ S, |fourthProxy t s cols i y (z y)| ^ 2 :=
        Finset.single_le_sum
          (f := fun y => |fourthProxy t s cols i y (z y)| ^ 2)
          (fun y hy => sq_nonneg _) hx
      have hterm : |fourthProxy t s cols i x (z x)| ^ 2 ≤
          K * power t kappa * H ^ 2 := hsingle.trans hsum
      have hdiv := div_le_div_of_nonneg_right hterm hH2.le
      have hcancel :
          (K * power t kappa * H ^ 2) / H ^ 2 = K * power t kappa := by
        field_simp [ne_of_gt hH]
      rw [hcancel] at hdiv
      have hquot : (|fourthProxy t s cols i x (z x)| / H) ^ 2 ≤
          K * power t kappa := by
        have heq :
            (|fourthProxy t s cols i x (z x)| / H) ^ 2 =
              |fourthProxy t s cols i x (z x)| ^ 2 / H ^ 2 := by ring
        rw [heq]
        exact hdiv
      have hhalf : 0 ≤ power t (kappa / 2) :=
        (Real.rpow_pos_of_pos ht _).le
      have hcoef : K ≤ (K + 1) ^ 2 := by nlinarith [sq_nonneg K]
      have hlarge : K * power t kappa ≤
          ((K + 1) * power t (kappa / 2)) ^ 2 := by
        calc
          K * power t kappa = K * power t (kappa / 2) ^ 2 := by
            rw [table_power_half_sq ht]
          _ ≤ (K + 1) ^ 2 * power t (kappa / 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          _ = ((K + 1) * power t (kappa / 2)) ^ 2 := by ring
      have htarget_nonneg : 0 ≤ (K + 1) * power t (kappa / 2) :=
        mul_nonneg (by linarith) hhalf
      calc
        |fourthProxy t s cols i x (z x) / H| =
            |fourthProxy t s cols i x (z x)| / H := by
              rw [abs_div, abs_of_pos hH]
        _ ≤ (K + 1) * power t (kappa / 2) :=
              le_of_sq_le_sq (hquot.trans hlarge) htarget_nonneg

theorem table_logFactor_nonneg {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    0 ≤ logFactor t := by
  have hinv : 1 ≤ 1 / t := by
    rw [le_div_iff₀ ht]
    nlinarith
  simp only [logFactor]
  exact add_nonneg (by norm_num) (Real.log_nonneg hinv)

/-- Turn the lag helper's uniform array estimate into its row estimates. -/
theorem lag_table_estimates {P Ω : Type} [Fintype P] [DecidableEq P]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t C K : ℝ) (s : State P) (S : Finset P)
    (ξ : P → Ω → ℝ) (ht : 0 < t) (ht1 : t < 1) (hC0 : 0 ≤ C) (hK : 0 ≤ K)
    (hmean : ∀ i, ‖∑ x ∈ S, ∫ ω, lagInc t s x (ξ x ω) i ∂μ‖ ≤
      K * (logFactor t * (power t (2 * AndersonAC.S45.beta) + Real.sqrt t) +
        logFactor t ^ 2 * power t (delta / 2)))
    (harray : ∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) →
      arrayA2sq S (fun i x => lagInc t s x (z x) i) ≤
        K * logFactor t ^ 2 * power t delta) :
    (∀ i, ‖∑ x ∈ S, ∫ ω, lagInc t s x (ξ x ω) i ∂μ‖ ≤
      K * (logFactor t * (power t (2 * AndersonAC.S45.beta) + Real.sqrt t) +
        logFactor t ^ 2 * power t (delta / 2))) ∧
    (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) → ∀ i,
      (∑ x ∈ S, ‖lagInc t s x (z x) i‖^2) ≤ K * logFactor t ^ 2 * power t delta) ∧
    (∀ x ∈ S, ∀ z, |z| ≤ C * Real.sqrt t → ∀ i,
      ‖lagInc t s x z i‖ ≤
        (K + 1) * logFactor t * power t (delta / 2)) := by
  have hlog : 0 ≤ logFactor t := table_logFactor_nonneg ht ht1
  have hhalf : 0 ≤ power t (delta / 2) := (Real.rpow_pos_of_pos ht _).le
  have hpower : 0 ≤ power t delta := (Real.rpow_pos_of_pos ht _).le
  have hcoef : K ≤ (K + 1) ^ 2 := by nlinarith [sq_nonneg K]
  let A (z : P → ℝ) (i : P) := ∑ x ∈ S, ‖lagInc t s x (z x) i‖ ^ 2
  have hA_nonneg (z : P → ℝ) (i : P) : 0 ≤ A z i := by
    dsimp [A]
    exact Finset.sum_nonneg fun x _ => sq_nonneg _
  have hA_le_array (z : P → ℝ) (i : P) :
      A z i ≤ arrayA2sq S (fun i x => lagInc t s x (z x) i) := by
    have h := norm_le_pi_norm (A z) i
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_nonneg z i)] at h
    simpa [A, arrayA2sq] using h
  constructor
  · exact hmean
  · constructor
    · intro z hz i
      exact (hA_le_array z i).trans (harray z hz)
    · intro x hx z hz i
      let zs : P → ℝ := fun y => if y = x then z else 0
      have hzs : ∀ y ∈ S, |zs y| ≤ C * Real.sqrt t := by
        intro y hy
        by_cases hxy : y = x
        · subst y
          simpa [zs] using hz
        · simp [zs, hxy]
          exact mul_nonneg hC0 (Real.sqrt_nonneg _)
      have hsum := (hA_le_array zs i).trans (harray zs hzs)
      have hsingle : ‖lagInc t s x z i‖ ^ 2 ≤
          ∑ y ∈ S, ‖lagInc t s y (zs y) i‖ ^ 2 := by
        have hsingle' := Finset.single_le_sum
          (f := fun y => ‖lagInc t s y (zs y) i‖ ^ 2)
          (fun y hy => sq_nonneg _) hx
        simpa [zs] using hsingle'
      have hterm : ‖lagInc t s x z i‖ ^ 2 ≤ K * logFactor t ^ 2 * power t delta :=
        hsingle.trans hsum
      have hlarge : K * logFactor t ^ 2 * power t delta ≤
          ((K + 1) * logFactor t * power t (delta / 2)) ^ 2 := by
        calc
          K * logFactor t ^ 2 * power t delta =
              K * (logFactor t ^ 2 * power t (delta / 2) ^ 2) := by
                rw [table_power_half_sq ht]
                ring
          _ ≤ (K + 1) ^ 2 * (logFactor t ^ 2 * power t (delta / 2) ^ 2) :=
                mul_le_mul_of_nonneg_right hcoef
                  (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = ((K + 1) * logFactor t * power t (delta / 2)) ^ 2 := by ring
      have htarget_nonneg : 0 ≤ (K + 1) * logFactor t * power t (delta / 2) :=
        mul_nonneg (mul_nonneg (by linarith) hlog) hhalf
      exact le_of_sq_le_sq (hterm.trans hlarge) htarget_nonneg

theorem table_smul_one_mono {P 𝕜 : Type*} [Fintype P] [DecidableEq P]
    [RCLike 𝕜] {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix P P 𝕜) ≤ b • (1 : Matrix P P 𝕜) := by
  rw [Matrix.le_iff]
  have hdiff : b • (1 : Matrix P P 𝕜) - a • 1 = (b - a) • 1 := by
    rw [← sub_smul]
  rw [hdiff]
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (sub_nonneg.mpr hab)


end AndersonAC.AgentS45
