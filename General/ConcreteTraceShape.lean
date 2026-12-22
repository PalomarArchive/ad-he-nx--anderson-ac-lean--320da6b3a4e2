module

public import AndersonAC.S45.GammaProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Adapted from Yao Xu, AgentS78/Construction/TileCoreA3b (Apache 2.0).
Single-deletion estimates for finite scalars bounded by a constant times the square root of the scale. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve.Trace
open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
set_option maxHeartbeats 1500000

theorem deleteState_isSymm {P_port : Type*} [Fintype P_port] [DecidableEq P_port] (t : ℝ) (s : S45.State P_port) (x : P_port) (ξ : ℝ)
    (hsym : s.g.IsSymm) : (S45.deleteState t s x ξ).g.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  change s.g j.1 i.1 - ((ξ : ℂ) + t * s.r x) * s.g j.1 x * s.g x i.1 /
      (1 + ((ξ : ℂ) + t * s.r x) * s.g x x) =
    s.g i.1 j.1 - ((ξ : ℂ) + t * s.r x) * s.g i.1 x * s.g x j.1 /
      (1 + ((ξ : ℂ) + t * s.r x) * s.g x x)
  rw [hsym.apply j.1 i.1, hsym.apply j.1 x, hsym.apply x i.1]
  ring

theorem ShellBounds_mono {P : Type*} [Fintype P] {d : ℕ} {C C1 : ℝ} {dist : P → P → ℝ}
    (hs : S45.ShellBounds d C dist) (hCC : C ≤ C1) : S45.ShellBounds d C1 dist where
  nonneg := hs.nonneg
  symmetric := hs.symmetric
  triangle := hs.triangle
  self := hs.self
  count u hu hu1 i := (hs.count u hu hu1 i).trans
    (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg hu.le _))
  second u hu hu1 i := (hs.second u hu hu1 i).trans
    (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg hu.le _))

lemma poly_small_power (e ε : ℝ) (he : 0 < e) (hε : 0 < ε) :
    ∃ t0 > 0, ∀ t, 0 < t → t < t0 → S45.power t e < ε := by
  refine ⟨S45.power ε (1 / e), Real.rpow_pos_of_pos hε _, ?_⟩
  intro t ht hlt
  have hpow : S45.power (S45.power ε (1 / e)) e = ε := by
    dsimp [S45.power]
    rw [← Real.rpow_mul hε.le]
    have hexp : (1 / e) * e = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  exact (Real.rpow_lt_rpow ht.le hlt he).trans_eq hpow

lemma poly_sum_subtype_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : S, f i.val) ≤ ∑ i, f i := by
  rw [← Finset.sum_subtype S (by intro i; rfl) f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hf i)

lemma poly_row_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : S45.CMat ι) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R) (i x : ι) :
    ∑ j, ‖h i j‖ * ‖h x j‖ ≤ R := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖h i j‖) (fun j => ‖h x j‖)
  have hi := hrow i
  have hx := hrow x
  have hprod : (∑ j, ‖h i j‖ ^ 2) * (∑ j, ‖h x j‖ ^ 2) ≤ R ^ 2 := by
    simpa [pow_two] using mul_le_mul hi hx (Finset.sum_nonneg fun j _ => sq_nonneg _) hR
  exact (sq_le_sq₀ (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hR).mp
    (hcs.trans hprod)

lemma poly_h_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (s : S45.State ι) (x : ι) (ξ : ℝ) (ht : 0 < t)
    (hden : 1 + ((ξ : ℂ) + t * s.r x) * s.g x x ≠ 0) :
    ∀ i j : S45.survivors x, (S45.deleteState t s x ξ).h t i j =
      s.h t i.val j.val - S45.gamma t s x ξ * s.h t i.val x * s.h t x j.val := by
  intro i j
  have hsqrt : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 ht))
  change (Real.sqrt t : ℂ) *
    (s.g i.val j.val - ((ξ : ℂ) + t * s.r x) * s.g i.val x * s.g x j.val /
      (1 + ((ξ : ℂ) + t * s.r x) * s.g x x)) =
    (Real.sqrt t : ℂ) * s.g i.val j.val -
      (((ξ : ℂ) + t * s.r x) /
        ((Real.sqrt t : ℂ) * (1 + ((ξ : ℂ) + t * s.r x) * s.g x x))) *
        ((Real.sqrt t : ℂ) * s.g i.val x) * ((Real.sqrt t : ℂ) * s.g x j.val)
  field_simp [hden, hsqrt]

lemma poly_gamma {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t G : ℝ) (s : S45.State ι) (x : ι) (ξ : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hG : 1 ≤ G) (hsmall : Real.sqrt t < (4 * G ^ 2)⁻¹)
    (hstate : ‖s.g x x‖ + ‖s.r x‖ ≤ G) (hξ : |ξ| ≤ G * Real.sqrt t) :
    (1 + ((ξ : ℂ) + t * s.r x) * s.g x x ≠ 0) ∧ ‖S45.gamma t s x ξ‖ ≤ 4 * G := by
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsqrt1 : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
  have hη : |ξ / Real.sqrt t| ≤ G := by
    rw [abs_div, abs_of_pos hsqrt, div_le_iff₀ hsqrt]
    exact hξ
  have hηeq : Real.sqrt t * (ξ / Real.sqrt t) = ξ := by field_simp
  have hb := AgentS45.gamma_pointwise_bounds G t (Real.sqrt t) (ξ / Real.sqrt t) ξ s x hG ht
    hsqrt hsqrt1 hsmall (Real.sq_sqrt ht.le) hηeq hη hstate
  exact ⟨hb.1, hb.2.1⟩

lemma poly_entry_small {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (s : S45.State ι) (ht : 0 < t) (ht1 : t ≤ 1)
    (hrow : ∀ i, s.fourthRow t Finset.univ i ≤ S45.rowCap t) :
    ∀ i j, ‖s.h t i j‖ ≤ S45.power t (1 / 4) := by
  intro i j
  have hfour : ‖s.h t i j‖ ^ 4 ≤ S45.rowCap t :=
    (Finset.single_le_sum (fun k _ => pow_nonneg (norm_nonneg _) 4)
      (Finset.mem_univ j)).trans (hrow i)
  have hcap : S45.rowCap t ≤ t := by
    calc
      S45.rowCap t = S45.power t (1 + S45.delta) := rfl
      _ ≤ S45.power t 1 := Real.rpow_le_rpow_of_exponent_ge ht ht1
        (by norm_num [S45.delta])
      _ = t := Real.rpow_one _
  have hv : 0 ≤ S45.power t (1 / 4) := Real.rpow_nonneg ht.le _
  have hpow : (S45.power t (1 / 4)) ^ 4 = t := by
    dsimp [S45.power]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hle : ‖s.h t i j‖ ^ 4 ≤ (S45.power t (1 / 4)) ^ 4 := by rw [hpow]; exact hfour.trans hcap
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hv (by norm_num : (4 : ℕ) ≠ 0)).mp hle

lemma poly_sqrt_cap {t : ℝ} (ht : 0 < t) :
    Real.sqrt (S45.rowCap t) / Real.sqrt t = S45.power t (S45.delta / 2) := by
  have hrowpos : 0 < S45.rowCap t := Real.rpow_pos_of_pos ht _
  have hrowExp : t ^ (1 + S45.delta) / t = t ^ S45.delta := by
    calc
      t ^ (1 + S45.delta) / t = t ^ (1 + S45.delta) / t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ ((1 + S45.delta) - 1) := (Real.rpow_sub ht (1 + S45.delta) 1).symm
      _ = t ^ S45.delta := by congr 1; ring
  have hleftsq : (Real.sqrt (S45.rowCap t) / Real.sqrt t) ^ 2 = S45.power t S45.delta := by
    rw [div_pow, Real.sq_sqrt hrowpos.le, Real.sq_sqrt ht.le, S45.rowCap, S45.power]
    exact hrowExp
  have hrightsq : S45.power t (S45.delta / 2) ^ 2 = S45.power t S45.delta := by
    dsimp [S45.power]
    rw [pow_two, ← Real.rpow_add ht]
    congr 1
    ring
  have hleftpos : 0 < Real.sqrt (S45.rowCap t) / Real.sqrt t := by positivity
  have hrightpos : 0 < S45.power t (S45.delta / 2) := Real.rpow_pos_of_pos ht _
  nlinarith

lemma poly_K_delta_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (s : S45.State ι) (x : ι) (ξ G : ℝ) (_hG : 0 ≤ G)
    (hγ : ‖S45.gamma t s x ξ‖ ≤ G)
    (hupdate : ∀ i j : S45.survivors x, (S45.deleteState t s x ξ).h t i j =
      s.h t i.val j.val - S45.gamma t s x ξ * s.h t i.val x * s.h t x j.val) :
    ∀ i j : S45.survivors x,
      ‖(S45.deleteState t s x ξ).K t i j - s.K t i.val j.val‖ ≤
        2 * G * ‖s.h t i.val x‖ * ‖s.h t i.val j.val‖ * ‖s.h t x j.val‖ +
          G ^ 2 * ‖s.h t i.val x‖ ^ 2 * ‖s.h t x j.val‖ ^ 2 := by
  intro i j
  change ‖((S45.deleteState t s x ξ).h t i j) ^ 2 - (s.h t i.val j.val) ^ 2‖ ≤ _
  rw [hupdate]
  have heq : (s.h t i.val j.val - S45.gamma t s x ξ * s.h t i.val x * s.h t x j.val) ^ 2 -
      (s.h t i.val j.val) ^ 2 =
      -2 * S45.gamma t s x ξ * s.h t i.val x * s.h t i.val j.val * s.h t x j.val +
        (S45.gamma t s x ξ) ^ 2 * (s.h t i.val x) ^ 2 * (s.h t x j.val) ^ 2 := by ring
  rw [heq]
  calc
    ‖_ + _‖ ≤ ‖-2 * S45.gamma t s x ξ * s.h t i.val x * s.h t i.val j.val * s.h t x j.val‖ +
        ‖(S45.gamma t s x ξ) ^ 2 * (s.h t i.val x) ^ 2 * (s.h t x j.val) ^ 2‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_mul, norm_pow, norm_neg]
      norm_num
      gcongr

lemma poly_K_delta_sums {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (s : S45.State ι) (x : ι) (ξ G R v : ℝ) (hG : 0 ≤ G) (hR : 0 ≤ R)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hγ : ‖S45.gamma t s x ξ‖ ≤ G) (hsymm : s.g.IsSymm)
    (hrow : ∀ i, ∑ j, ‖s.h t i j‖ ^ 2 ≤ R) (hentry : ∀ i j, ‖s.h t i j‖ ≤ v)
    (hupdate : ∀ i j : S45.survivors x, (S45.deleteState t s x ξ).h t i j =
      s.h t i.val j.val - S45.gamma t s x ξ * s.h t i.val x * s.h t x j.val) :
    (∀ i : S45.survivors x, ∑ j : S45.survivors x,
      ‖(S45.deleteState t s x ξ).K t i j - s.K t i.val j.val‖ ≤ (2 * G + G ^ 2) * R * v) ∧
    (∀ j : S45.survivors x, ∑ i : S45.survivors x,
      ‖(S45.deleteState t s x ξ).K t i j - s.K t i.val j.val‖ ≤ (2 * G + G ^ 2) * R * v) := by
  classical
  have hprod (i : S45.survivors x) : (∑ j : S45.survivors x,
      ‖s.h t i.val j.val‖ * ‖s.h t x j.val‖) ≤ R :=
    (poly_sum_subtype_le (S45.survivors x) _ (fun j => by positivity)).trans
      (poly_row_product (s.h t) R hR hrow i.val x)
  have hxsum : (∑ j : S45.survivors x, ‖s.h t x j.val‖ ^ 2) ≤ R :=
    (poly_sum_subtype_le (S45.survivors x) _ (fun j => sq_nonneg _)).trans (hrow x)
  have hrowDelta (i : S45.survivors x) : (∑ j : S45.survivors x,
      ‖(S45.deleteState t s x ξ).K t i j - s.K t i.val j.val‖) ≤ (2 * G + G ^ 2) * R * v := by
    have hi := hentry i.val x
    have hi2 : ‖s.h t i.val x‖ ^ 2 ≤ v := by
      have hiSq : ‖s.h t i.val x‖ ^ 2 ≤ v ^ 2 := (sq_le_sq₀ (norm_nonneg _) hv).2 hi
      nlinarith [mul_nonneg hv (sub_nonneg.mpr hv1)]
    calc
      (∑ j : S45.survivors x, ‖(S45.deleteState t s x ξ).K t i j - s.K t i.val j.val‖) ≤
          ∑ j : S45.survivors x, (2 * G * ‖s.h t i.val x‖ * ‖s.h t i.val j.val‖ * ‖s.h t x j.val‖ +
            G ^ 2 * ‖s.h t i.val x‖ ^ 2 * ‖s.h t x j.val‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => poly_K_delta_entry t s x ξ G hG hγ hupdate i j
      _ = 2 * G * ‖s.h t i.val x‖ *
          (∑ j : S45.survivors x, ‖s.h t i.val j.val‖ * ‖s.h t x j.val‖) +
          G ^ 2 * ‖s.h t i.val x‖ ^ 2 * (∑ j : S45.survivors x, ‖s.h t x j.val‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ 2 * G * v * R + G ^ 2 * v * R := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) (hprod i)
            (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hi2 (sq_nonneg G)) hxsum
            (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)
      _ = (2 * G + G ^ 2) * R * v := by ring
  have hnewSym := deleteState_isSymm t s x ξ hsymm
  have hdeltaSym (i j : S45.survivors x) :
      (S45.deleteState t s x ξ).K t i j - s.K t i.val j.val =
        (S45.deleteState t s x ξ).K t j i - s.K t j.val i.val := by
    simp only [S45.State.K, S45.entrywiseSquare, AndersonAC.Blueprint.entrywiseSquare,
      S45.State.h, Matrix.smul_apply, smul_eq_mul]
    rw [hnewSym.apply i j, hsymm.apply i.val j.val]
  refine ⟨hrowDelta, ?_⟩
  intro j
  calc
    (∑ i : S45.survivors x, ‖(S45.deleteState t s x ξ).K t i j - s.K t i.val j.val‖) =
        ∑ i : S45.survivors x, ‖(S45.deleteState t s x ξ).K t j i - s.K t j.val i.val‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hdeltaSym]
    _ ≤ _ := hrowDelta j

lemma poly_restrict_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : S45.CMat ι) (S : Finset ι) : ‖S45.restrict A S‖ ≤ ‖A‖ := by
  classical
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro y
  let v : ι → ℂ := fun i => if hi : i ∈ S then y.ofLp ⟨i, hi⟩ else 0
  let z : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hz : ‖z‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i, ‖v i‖ ^ 2) = ∑ i : S, ‖y.ofLp i‖ ^ 2
    have hout : (∑ i ∈ S, ‖v i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [v, hi]
    calc
      (∑ i, ‖v i‖ ^ 2) = ∑ i ∈ S, ‖v i‖ ^ 2 := hout.symm
      _ = ∑ i : S, ‖v i.val‖ ^ 2 := Finset.sum_subtype S (by intro i; rfl) _
      _ = ∑ i : S, ‖y.ofLp i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        simp [v, i.property]
  have hrestrict (i : S) :
      (Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) (S45.restrict A S) y).ofLp i =
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A z).ofLp i.val := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    change (∑ j : S, A i.val j.val * y.ofLp j) = ∑ j, A i.val j * v j
    have hout : (∑ j ∈ S, A i.val j * v j) = ∑ j, A i.val j * v j := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      simp [v, hj]
    calc
      (∑ j : S, A i.val j.val * y.ofLp j) = ∑ j : S, A i.val j.val * v j.val := by
        apply Finset.sum_congr rfl
        intro j _
        simp [v, j.property]
      _ = ∑ j ∈ S, A i.val j * v j :=
        (Finset.sum_subtype S (by intro j; rfl) (fun j => A i.val j * v j)).symm
      _ = ∑ j, A i.val j * v j := hout
  have hproj : ‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) (S45.restrict A S) y‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hh : (∑ i : S, ‖(Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) (S45.restrict A S) y).ofLp i‖ ^ 2) =
        ∑ i : S, ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A z).ofLp i.val‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrestrict]
    rw [hh]
    exact poly_sum_subtype_le S (fun i => ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A z).ofLp i‖ ^ 2)
      (fun i => sq_nonneg _)
  calc
    ‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) (S45.restrict A S) y‖ ≤
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A z‖ := hproj
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖z‖ :=
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm z
    _ = ‖A‖ * ‖y‖ := by
      have hnorm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ = ‖A‖ :=
        (Matrix.l2_opNorm_toEuclideanCLM A).symm
      rw [hz, hnorm]

lemma poly_diag_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (s : S45.State ι) (ht : 0 < t) (_ht1 : t ≤ 1)
    (hsym : s.g.IsSymm) (hrow : ∀ i, s.fourthRow t Finset.univ i ≤ S45.rowCap t)
    (x : ι) (ξ G : ℝ) (hγ : ‖S45.gamma t s x ξ‖ ≤ G) (hG : 0 ≤ G)
    (hden : 1 + ((ξ : ℂ) + t * s.r x) * s.g x x ≠ 0) :
    ∀ i : S45.survivors x, ‖(S45.deleteState t s x ξ).g i i - s.g i.val i.val‖ ≤ G * S45.power t (S45.delta / 2) := by
  intro i
  have hroot := Real.sqrt_pos.2 ht
  have hupdate := poly_h_update t s x ξ ht hden i i
  have hscale : (Real.sqrt t : ℂ) *
      ((S45.deleteState t s x ξ).g i i - s.g i.val i.val) =
      -S45.gamma t s x ξ * s.h t i.val x * s.h t x i.val := by
    change (Real.sqrt t : ℂ) * (S45.deleteState t s x ξ).g i i =
      (Real.sqrt t : ℂ) * s.g i.val i.val -
        S45.gamma t s x ξ * s.h t i.val x * s.h t x i.val at hupdate
    linear_combination hupdate
  have hsmall : ‖s.h t i.val x‖ ^ 2 ≤ Real.sqrt (S45.rowCap t) := by
    have hfour : ‖s.h t i.val x‖ ^ 4 ≤ S45.rowCap t :=
      (Finset.single_le_sum (fun j _ => pow_nonneg (norm_nonneg _) 4)
        (Finset.mem_univ x)).trans (hrow i.val)
    have hrootSq : Real.sqrt (S45.rowCap t) ^ 2 = S45.rowCap t :=
      Real.sq_sqrt (Real.rpow_nonneg ht.le _)
    nlinarith [Real.sqrt_nonneg (S45.rowCap t), sq_nonneg ‖s.h t i.val x‖]
  have hnorm : Real.sqrt t * ‖(S45.deleteState t s x ξ).g i i - s.g i.val i.val‖ ≤
      G * Real.sqrt (S45.rowCap t) := by
    have heq := congrArg norm hscale
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hroot] at heq
    have hsymm_h : s.h t x i.val = s.h t i.val x := by simp [S45.State.h, hsym.apply]
    rw [hsymm_h] at heq
    rw [heq]
    calc
      ‖S45.gamma t s x ξ‖ * ‖s.h t i.val x‖ * ‖s.h t i.val x‖ =
          ‖S45.gamma t s x ξ‖ * ‖s.h t i.val x‖ ^ 2 := by ring
      _ ≤ G * Real.sqrt (S45.rowCap t) := mul_le_mul hγ hsmall (sq_nonneg _) hG
  calc
    ‖(S45.deleteState t s x ξ).g i i - s.g i.val i.val‖ ≤ G * Real.sqrt (S45.rowCap t) / Real.sqrt t :=
      (le_div_iff₀ hroot).2 (by simpa [mul_comm] using hnorm)
    _ = G * S45.power t (S45.delta / 2) := by rw [mul_div_assoc, poly_sqrt_cap ht]

lemma poly_power_mul {t : ℝ} (ht : 0 < t) (e f : ℝ) :
    S45.power t e * S45.power t f = S45.power t (e + f) := (Real.rpow_add ht e f).symm

lemma poly_power_pow {t : ℝ} (ht : 0 < t) (e : ℝ) (k : ℕ) :
    S45.power t e ^ k = S45.power t (e * (k : ℝ)) := by
  dsimp [S45.power]
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]

lemma poly_mono {t e f : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hef : e ≤ f) : S45.power t (-e) ≤ S45.power t (-f) :=
  Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)

lemma poly_exp_mono {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    Real.exp (-b * r) ≤ Real.exp (-a * r) := Real.exp_le_exp.mpr (by nlinarith)

lemma poly_shell_subtype {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {C : ℝ} {dist : ι → ι → ℝ} (hs : S45.ShellBounds d C dist) (S : Finset ι) :
    S45.ShellBounds d C (fun i j : S => dist i.val j.val) := by
  refine ⟨fun i j => hs.nonneg _ _, fun i j => hs.symmetric _ _,
    fun i j k => hs.triangle _ _ _, fun i => hs.self _, ?_, ?_⟩
  · intro u hu hu1 i
    exact (poly_sum_subtype_le S _ (fun j => Real.exp_nonneg _)).trans (hs.count u hu hu1 i.val)
  · intro u hu hu1 i
    exact (poly_sum_subtype_le S _ (fun j => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))).trans
      (hs.second u hu hu1 i.val)

lemma poly_shell_poly {ι : Type*} [Fintype ι] {d : ℕ}
    {C : ℝ} {dist : ι → ι → ℝ} (hs : S45.ShellBounds d C dist)
    {t c : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) (i : ι) :
    ∑ j, Real.exp (-c * t ^ 3 * dist i j) ≤
      (C * S45.power c (-(d : ℝ))) * S45.power t (-3 * (d : ℝ)) := by
  have hu : 0 < c * t ^ 3 := by positivity
  have hu1 : c * t ^ 3 ≤ 1 := by
    have ht3 : t ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ ht.le ht1 3
    nlinarith
  have hpower : S45.power (c * t ^ 3) (-(d : ℝ)) =
      S45.power c (-(d : ℝ)) * S45.power t (-3 * (d : ℝ)) := by
    dsimp [S45.power]
    rw [Real.mul_rpow hc.le (by positivity : 0 ≤ t ^ 3), ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le]
    congr 2
    ring
  have hh := hs.count (c * t ^ 3) hu hu1 i
  have hsum : (∑ j, Real.exp (-(c * t ^ 3) * dist i j)) =
      ∑ j, Real.exp (-c * t ^ 3 * dist i j) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  rw [hsum, hpower] at hh
  simpa [mul_assoc] using hh

lemma poly_convolution_sum {ι : Type*} [Fintype ι] {d : ℕ}
    {C : ℝ} {dist : ι → ι → ℝ} (hs : S45.ShellBounds d C dist)
    {t c : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) (i x : ι) :
    ∑ j, Real.exp (-(2 * c) * t ^ 3 * dist i j) *
      Real.exp (-(2 * c) * t ^ 3 * dist j x) ≤
      Real.exp (-c * t ^ 3 * dist i x) *
        ((C * S45.power c (-(d : ℝ))) * S45.power t (-3 * (d : ℝ))) := by
  have hcu : 0 ≤ c * t ^ 3 := by positivity
  have hterm (j : ι) : Real.exp (-(2 * c) * t ^ 3 * dist i j) *
      Real.exp (-(2 * c) * t ^ 3 * dist j x) ≤
        Real.exp (-c * t ^ 3 * dist i x) * Real.exp (-c * t ^ 3 * dist i j) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htri := hs.triangle i j x
    have hn := hs.nonneg j x
    nlinarith
  calc
    _ ≤ ∑ j, Real.exp (-c * t ^ 3 * dist i x) * Real.exp (-c * t ^ 3 * dist i j) :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = Real.exp (-c * t ^ 3 * dist i x) * (∑ j, Real.exp (-c * t ^ 3 * dist i j)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (poly_shell_poly hs ht ht1 hc hc1 i) (Real.exp_nonneg _)

lemma poly_quartic_difference (a b : ℂ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ‖a‖ ≤ M) (hab : ‖a - b‖ ≤ M) :
    |‖a - b‖ ^ 4 - ‖a‖ ^ 4| ≤ 4 * M ^ 3 * ‖b‖ := by
  have hdiff : |‖a - b‖ - ‖a‖| ≤ ‖b‖ := by
    simpa using abs_norm_sub_norm_le (a - b) a
  have heq : ‖a - b‖ ^ 4 - ‖a‖ ^ 4 =
      (‖a - b‖ - ‖a‖) * (‖a - b‖ + ‖a‖) * (‖a - b‖ ^ 2 + ‖a‖ ^ 2) := by ring
  rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a - b‖ + ‖a‖),
    abs_of_nonneg (by positivity : 0 ≤ ‖a - b‖ ^ 2 + ‖a‖ ^ 2)]
  have hsum : ‖a - b‖ + ‖a‖ ≤ 2 * M := by linarith
  have hsq : ‖a - b‖ ^ 2 + ‖a‖ ^ 2 ≤ 2 * M ^ 2 := by
    nlinarith [(sq_le_sq₀ (norm_nonneg _) hM).2 ha, (sq_le_sq₀ (norm_nonneg _) hM).2 hab]
  calc
    _ ≤ ‖b‖ * (2 * M) * (2 * M ^ 2) :=
      mul_le_mul (mul_le_mul hdiff hsum (by positivity) (norm_nonneg _)) hsq
        (by positivity) (by positivity)
    _ = 4 * M ^ 3 * ‖b‖ := by ring

lemma poly_decay_constant {C B t u r : ℝ} (hC : 0 < C) (hCB : C ≤ B)
    (_ht : 0 < t) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    C / Real.sqrt t * Real.exp (-u * r / C) ≤
      B / Real.sqrt t * Real.exp (-u * r / B) := by
  have hB : 0 < B := hC.trans_le hCB
  have hcoeff : C / Real.sqrt t ≤ B / Real.sqrt t := div_le_div_of_nonneg_right hCB (Real.sqrt_nonneg _)
  have hdiv : u * r / B ≤ u * r / C := div_le_div_of_nonneg_left (mul_nonneg hu hr) hC hCB
  exact mul_le_mul hcoeff (Real.exp_le_exp.mpr (by
    simpa only [neg_mul, neg_div] using neg_le_neg hdiv)) (Real.exp_nonneg _)
    (div_nonneg hB.le (Real.sqrt_nonneg _))

lemma poly_two_leg_decay {ι : Type*} [Fintype ι] {d : ℕ}
    (h : S45.CMat ι) (dist : ι → ι → ℝ) {C : ℝ} (hs : S45.ShellBounds d C dist)
    (A a L F : ℝ) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hsmall : ∀ i j, F * ‖h i j‖ ≤ 1)
    (hdec : ∀ i j, L < dist i j → ‖h i j‖ ≤ A * Real.exp (-a * dist i j))
    (i x j : ι) (hij : 2 * L < dist i j) :
    F * (‖h i x‖ * ‖h x j‖) ≤ A * Real.exp (-(a / 2) * dist i j) := by
  by_cases hix : dist i j / 2 ≤ dist i x
  · have hfar : L < dist i x := by linarith
    have hnorm := hdec i x hfar
    calc
      F * (‖h i x‖ * ‖h x j‖) = ‖h i x‖ * (F * ‖h x j‖) := by ring
      _ ≤ ‖h i x‖ := by simpa using
        (mul_le_mul_of_nonneg_left (hsmall x j) (norm_nonneg (h i x)))
      _ ≤ A * Real.exp (-a * dist i x) := hnorm
      _ ≤ A * Real.exp (-(a / 2) * dist i j) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hA
  · have hxj : dist i j / 2 ≤ dist x j := by
      have hh := hs.triangle i x j
      linarith
    have hfar : L < dist x j := by linarith
    calc
      F * (‖h i x‖ * ‖h x j‖) = F * ‖h i x‖ * ‖h x j‖ := by ring
      _ ≤ ‖h x j‖ := by simpa using
        (mul_le_mul_of_nonneg_right (hsmall i x) (norm_nonneg (h x j)))
      _ ≤ A * Real.exp (-a * dist x j) := hdec x j hfar
      _ ≤ A * Real.exp (-(a / 2) * dist i j) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hA

lemma poly_updated_decay {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (t B : ℝ) (s : S45.State ι) (dist : ι → ι → ℝ) (hshell : S45.ShellBounds d B dist)
    (x : ι) (ξ a L G F : ℝ) (ht : 0 < t) (hB : 0 < B) (ha : 0 ≤ a) (hG : 0 ≤ G)
    (hγ : ‖S45.gamma t s x ξ‖ ≤ G * F) (hsmall : ∀ i j, F * ‖s.h t i j‖ ≤ 1)
    (hdec : ∀ i j, L < dist i j → ‖s.h t i j‖ ≤ B / Real.sqrt t * Real.exp (-a * dist i j))
    (hden : 1 + ((ξ : ℂ) + t * s.r x) * s.g x x ≠ 0)
    (i j : S45.survivors x) (hij : 2 * L < dist i.val j.val) (hdir : L < dist i.val j.val) :
    ‖(S45.deleteState t s x ξ).h t i j‖ ≤
      (1 + G) * (B / Real.sqrt t) * Real.exp (-(a / 2) * dist i.val j.val) := by
  have hprod := poly_two_leg_decay (s.h t) dist hshell (B / Real.sqrt t) a L F
    (by positivity) ha hsmall hdec i.val x j.val hij
  have hnorm : ‖s.h t i.val j.val‖ ≤ B / Real.sqrt t * Real.exp (-(a / 2) * dist i.val j.val) :=
    (hdec i.val j.val hdir).trans (mul_le_mul_of_nonneg_left
      (poly_exp_mono (by nlinarith : a / 2 ≤ a) (hshell.nonneg _ _)) (by positivity))
  rw [poly_h_update t s x ξ ht hden]
  calc
    ‖s.h t i.val j.val - S45.gamma t s x ξ * s.h t i.val x * s.h t x j.val‖ ≤
        ‖s.h t i.val j.val‖ + ‖S45.gamma t s x ξ * s.h t i.val x * s.h t x j.val‖ := norm_sub_le _ _
    _ ≤ B / Real.sqrt t * Real.exp (-(a / 2) * dist i.val j.val) +
        G * (B / Real.sqrt t * Real.exp (-(a / 2) * dist i.val j.val)) := by
      apply add_le_add hnorm
      simp only [norm_mul]
      calc
        ‖S45.gamma t s x ξ‖ * ‖s.h t i.val x‖ * ‖s.h t x j.val‖ =
            ‖S45.gamma t s x ξ‖ * (‖s.h t i.val x‖ * ‖s.h t x j.val‖) := by ring
        _ ≤ G * F * (‖s.h t i.val x‖ * ‖s.h t x j.val‖) :=
          mul_le_mul_of_nonneg_right hγ (by positivity)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hG
    _ = _ := by ring

lemma poly_sqrt_inv_le {t B : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hB : 0 ≤ B) : B / Real.sqrt t ≤ B * S45.power t (-1) := by
  have hsqrt_le_one : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
  have htsqrt : t ≤ Real.sqrt t := by
    have hmul := Real.mul_self_sqrt ht.le
    have hle : Real.sqrt t * Real.sqrt t ≤ Real.sqrt t * 1 :=
      mul_le_mul_of_nonneg_left hsqrt_le_one (Real.sqrt_nonneg _)
    rw [hmul] at hle
    simpa using hle
  have hdiv : 1 / Real.sqrt t ≤ 1 / t := one_div_le_one_div_of_le ht htsqrt
  have hdiv' : (Real.sqrt t)⁻¹ ≤ t⁻¹ := by simpa [one_div] using hdiv
  have hpow_inv : S45.power t (-1) = t⁻¹ := by
    dsimp [S45.power]
    rw [Real.rpow_neg ht.le, Real.rpow_one]
  rw [hpow_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hdiv' hB

lemma poly_K_le_h {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ} {s : S45.State ι}
    (hsmall : ∀ a b, ‖s.h t a b‖ ≤ 1) (a b : ι) :
    ‖s.K t a b‖ ≤ ‖s.h t a b‖ ∧ s.F t a b ≤ ‖s.h t a b‖ := by
  have h1 : ‖s.h t a b‖ ≤ 1 := hsmall a b
  have hnn : 0 ≤ ‖s.h t a b‖ := norm_nonneg _
  have hsq : ‖s.h t a b‖ ^ 2 ≤ ‖s.h t a b‖ := by nlinarith
  have hK : ‖s.K t a b‖ = ‖s.h t a b‖ ^ 2 := by
    change ‖(s.h t a b) ^ 2‖ = ‖s.h t a b‖ ^ 2
    exact norm_pow _ 2
  have hF : s.F t a b = ‖s.h t a b‖ ^ 2 := rfl
  exact ⟨hK.trans_le hsq, hF.trans_le hsq⟩

lemma poly_Jinc_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {t G : ℝ}
    {s : S45.State ι} {x : ι} {ξ : ℝ} (hG : 0 ≤ G)
    (hsmall : ∀ a b, ‖s.h t a b‖ ≤ 1)
    (hγ : ‖S45.gamma t s x ξ‖ ≤ G)
    (hKinv : ‖(1 - s.K t x x)⁻¹‖ ≤ 4) (i j : ι) :
    ‖S45.Jinc t s x ξ i j‖ ≤
      (2 * G + G ^ 2 + 4) * (‖s.h t i x‖ * ‖s.h t x j‖) := by
  classical
  by_cases hi : i ∈ S45.survivors x
  · by_cases hj : j ∈ S45.survivors x
    · have hJeq : S45.Jinc t s x ξ i j =
          -2 * S45.gamma t s x ξ * s.h t i x * s.h t i j * s.h t x j +
            ((S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹) * s.K t i x * s.K t x j := by
        simp [S45.Jinc, S45.pad, hi, hj]
      rw [hJeq]
      have hKix := (poly_K_le_h hsmall i x).1
      have hKxj := (poly_K_le_h hsmall x j).1
      have hhij := hsmall i j
      have hfirst : ‖-2 * S45.gamma t s x ξ * s.h t i x * s.h t i j * s.h t x j‖ ≤
          2 * G * (‖s.h t i x‖ * ‖s.h t x j‖) := by
        simp only [norm_mul, norm_neg, Complex.norm_ofNat]
        have h1 : ‖S45.gamma t s x ξ‖ * ‖s.h t i x‖ * ‖s.h t i j‖ * ‖s.h t x j‖ ≤
            G * ‖s.h t i x‖ * 1 * ‖s.h t x j‖ := by
          gcongr
        nlinarith
      have hsecond : ‖((S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹) * s.K t i x * s.K t x j‖ ≤
          (G ^ 2 + 4) * (‖s.h t i x‖ * ‖s.h t x j‖) := by
        simp only [norm_mul]
        have hcoeff : ‖(S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹‖ ≤ G ^ 2 + 4 := by
          calc
            ‖(S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹‖ ≤
                ‖(S45.gamma t s x ξ) ^ 2‖ + ‖(1 - s.K t x x)⁻¹‖ := norm_sub_le _ _
            _ ≤ G ^ 2 + 4 := by
              rw [norm_pow]
              exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hγ 2) hKinv
        have hprod : ‖s.K t i x‖ * ‖s.K t x j‖ ≤ ‖s.h t i x‖ * ‖s.h t x j‖ :=
          mul_le_mul hKix hKxj (norm_nonneg _) (norm_nonneg _)
        calc
          ‖(S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹‖ * ‖s.K t i x‖ * ‖s.K t x j‖ =
              ‖(S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹‖ * (‖s.K t i x‖ * ‖s.K t x j‖) := by ring
          _ ≤ (G ^ 2 + 4) * (‖s.h t i x‖ * ‖s.h t x j‖) :=
            mul_le_mul hcoeff hprod (by positivity) (by positivity)
      calc
        ‖-2 * S45.gamma t s x ξ * s.h t i x * s.h t i j * s.h t x j +
            ((S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹) * s.K t i x * s.K t x j‖ ≤
            ‖-2 * S45.gamma t s x ξ * s.h t i x * s.h t i j * s.h t x j‖ +
              ‖((S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹) * s.K t i x * s.K t x j‖ :=
          norm_add_le _ _
        _ ≤ 2 * G * (‖s.h t i x‖ * ‖s.h t x j‖) +
            (G ^ 2 + 4) * (‖s.h t i x‖ * ‖s.h t x j‖) := add_le_add hfirst hsecond
        _ = (2 * G + G ^ 2 + 4) * (‖s.h t i x‖ * ‖s.h t x j‖) := by ring
    · have hJeq : S45.Jinc t s x ξ i j = 0 := by simp [S45.Jinc, S45.pad, hi, hj]
      rw [hJeq, norm_zero]
      positivity
  · have hJeq : S45.Jinc t s x ξ i j = 0 := by simp [S45.Jinc, S45.pad, hi]
    rw [hJeq, norm_zero]
    positivity

lemma poly_Ledge_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {t B G P0 : ℝ}
    {s : S45.State ι} {x : ι} {ξ : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hP0 : 0 ≤ P0)
    (hsmall : ∀ a b, ‖s.h t a b‖ ≤ 1)
    (hγ : ‖S45.gamma t s x ξ‖ ≤ G)
    (hpivot : |s.p x / (s.q x - s.p x * s.F t x x)| ≤ P0)
    (i j : S45.survivors x) (hpi : |s.p i.val| ≤ B) (hpj : |s.p j.val| ≤ B) :
    |S45.Ledge t s x ξ i j| ≤
      B ^ 2 * (2 * G + G ^ 2 + P0) * (‖s.h t i.val x‖ * ‖s.h t x j.val‖) := by
  have hFix := (poly_K_le_h hsmall i.val x).2
  have hFxj := (poly_K_le_h hsmall x j.val).2
  have hhij := hsmall i.val j.val
  have hFnn (a b : ι) : 0 ≤ s.F t a b := by simp [S45.State.F, S45.entryAbsSquare]
  have hLdef : S45.Ledge t s x ξ i j = (s.p i.val * s.p j.val) *
      ((-2 * (S45.gamma t s x ξ * star (s.h t i.val j.val) * s.h t i.val x *
        s.h t x j.val).re) +
        ((‖S45.gamma t s x ξ‖ ^ 2 - s.p x / (s.q x - s.p x * s.F t x x)) *
          (s.F t i.val x * s.F t x j.val))) := by
    dsimp [S45.Ledge]
    ring_nf
  rw [hLdef, abs_mul]
  have hpij : |s.p i.val * s.p j.val| ≤ B ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hpi hpj (abs_nonneg _) hB).trans_eq (by ring)
  have hfirst : |-2 * (S45.gamma t s x ξ * star (s.h t i.val j.val) * s.h t i.val x *
      s.h t x j.val).re| ≤ 2 * G * (‖s.h t i.val x‖ * ‖s.h t x j.val‖) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hre : |(S45.gamma t s x ξ * star (s.h t i.val j.val) * s.h t i.val x *
        s.h t x j.val).re| ≤ G * (‖s.h t i.val x‖ * ‖s.h t x j.val‖) := by
      calc
        |(S45.gamma t s x ξ * star (s.h t i.val j.val) * s.h t i.val x *
            s.h t x j.val).re| ≤
            ‖S45.gamma t s x ξ * star (s.h t i.val j.val) * s.h t i.val x * s.h t x j.val‖ :=
          Complex.abs_re_le_norm _
        _ = ‖S45.gamma t s x ξ‖ * ‖s.h t i.val j.val‖ * ‖s.h t i.val x‖ * ‖s.h t x j.val‖ := by
          simp only [norm_mul, norm_star]
        _ ≤ G * 1 * ‖s.h t i.val x‖ * ‖s.h t x j.val‖ := by gcongr
        _ = G * (‖s.h t i.val x‖ * ‖s.h t x j.val‖) := by ring
    nlinarith
  have hsecond : |(‖S45.gamma t s x ξ‖ ^ 2 - s.p x / (s.q x - s.p x * s.F t x x)) *
      (s.F t i.val x * s.F t x j.val)| ≤
      (G ^ 2 + P0) * (‖s.h t i.val x‖ * ‖s.h t x j.val‖) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hFnn _ _) (hFnn _ _))]
    have hcoeff : |‖S45.gamma t s x ξ‖ ^ 2 - s.p x / (s.q x - s.p x * s.F t x x)| ≤ G ^ 2 + P0 := by
      have h1 : ‖S45.gamma t s x ξ‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hγ 2
      have h2 := abs_le.mp hpivot
      rw [abs_le]
      constructor <;> linarith [sq_nonneg ‖S45.gamma t s x ξ‖]
    have hFprod : s.F t i.val x * s.F t x j.val ≤ ‖s.h t i.val x‖ * ‖s.h t x j.val‖ :=
      mul_le_mul hFix hFxj (hFnn _ _) (norm_nonneg _)
    exact mul_le_mul hcoeff hFprod (mul_nonneg (hFnn _ _) (hFnn _ _)) (by positivity)
  have hsum := (abs_add_le _ _).trans (add_le_add hfirst hsecond)
  calc
    |s.p i.val * s.p j.val| *
        |(-2 * (S45.gamma t s x ξ * star (s.h t i.val j.val) * s.h t i.val x *
          s.h t x j.val).re) +
          ((‖S45.gamma t s x ξ‖ ^ 2 - s.p x / (s.q x - s.p x * s.F t x x)) *
            (s.F t i.val x * s.F t x j.val))| ≤
        B ^ 2 * (2 * G * (‖s.h t i.val x‖ * ‖s.h t x j.val‖) +
          (G ^ 2 + P0) * (‖s.h t i.val x‖ * ‖s.h t x j.val‖)) :=
      mul_le_mul hpij hsum (abs_nonneg _) (sq_nonneg _)
    _ = B ^ 2 * (2 * G + G ^ 2 + P0) * (‖s.h t i.val x‖ * ‖s.h t x j.val‖) := by ring

lemma poly_two_factor_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {t B : ℝ}
    {s : S45.State ι} {dist : ι → ι → ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hB : 0 < B)
    (hsym : ∀ a b, dist a b = dist b a)
    (hdec : ∀ i j, ‖s.h t i j‖ ≤ B / Real.sqrt t * Real.exp (-t ^ 3 * dist i j / B))
    (i x j : ι) :
    ‖s.h t i x‖ * ‖s.h t x j‖ ≤
      B ^ 2 * S45.power t (-2) * Real.exp (-t ^ 3 * (dist i x + dist j x) / B) := by
  have hBsimp : B / Real.sqrt t ≤ B * S45.power t (-1) := poly_sqrt_inv_le ht ht1 hB.le
  have hBpow : 0 ≤ B * S45.power t (-1) := mul_nonneg hB.le (Real.rpow_nonneg ht.le _)
  have hhdec (a b : ι) : ‖s.h t a b‖ ≤
      (B * S45.power t (-1)) * Real.exp (-t ^ 3 * dist a b / B) :=
    (hdec a b).trans (mul_le_mul_of_nonneg_right hBsimp (Real.exp_nonneg _))
  have h1 := hhdec i x
  have h2 : ‖s.h t x j‖ ≤ (B * S45.power t (-1)) * Real.exp (-t ^ 3 * dist j x / B) := by
    have hh := hhdec x j; rwa [hsym x j] at hh
  have hexp : Real.exp (-t ^ 3 * dist i x / B) * Real.exp (-t ^ 3 * dist j x / B) =
      Real.exp (-t ^ 3 * (dist i x + dist j x) / B) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow12 : S45.power t (-1 : ℝ) * S45.power t (-1 : ℝ) = S45.power t (-2 : ℝ) := by
    rw [poly_power_mul ht]; congr 1; ring
  calc
    ‖s.h t i x‖ * ‖s.h t x j‖ ≤
        ((B * S45.power t (-1)) * Real.exp (-t ^ 3 * dist i x / B)) *
          ((B * S45.power t (-1)) * Real.exp (-t ^ 3 * dist j x / B)) :=
      mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hBpow (Real.exp_nonneg _))
    _ = B ^ 2 * (S45.power t (-1) * S45.power t (-1)) *
        (Real.exp (-t ^ 3 * dist i x / B) * Real.exp (-t ^ 3 * dist j x / B)) := by ring
    _ = B ^ 2 * S45.power t (-2) * Real.exp (-t ^ 3 * (dist i x + dist j x) / B) := by
      rw [hpow12, hexp]

lemma absorb_const_into_power {t A E C_tail : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (_hA : 0 ≤ A) (htA : t ≤ 1 / (1 + A)) (hEC : E + 1 ≤ C_tail) :
    A * S45.power t (-E) ≤ S45.power t (-C_tail) := by
  have h1A : 0 < 1 + A := by linarith
  have hAt : A ≤ S45.power t (-1) := by
    have hpow : S45.power t (-1) = t⁻¹ := by
      dsimp [S45.power]; rw [Real.rpow_neg ht.le, Real.rpow_one]
    rw [hpow, ← one_div]
    have hle : 1 + A ≤ 1 / t := (le_div_iff₀ ht).mpr (by
      have := (le_div_iff₀ h1A).mp htA; linarith)
    linarith
  calc A * S45.power t (-E)
      ≤ S45.power t (-1) * S45.power t (-E) :=
        mul_le_mul_of_nonneg_right hAt (Real.rpow_nonneg ht.le _)
    _ = S45.power t (-(E + 1)) := by
        rw [poly_power_mul ht]; congr 1; ring
    _ ≤ S45.power t (-C_tail) := poly_mono ht ht1 hEC

end AndersonAC.AgentS45.NoReserve.Trace
