module

-- Adapted from LagSupport by Yao Xu (Apache 2.0), with the estimates separated.
public import AndersonAC.S45.LagParts.Linear

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
set_option maxHeartbeats 5000000
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder

namespace AndersonAC.AgentS45.LagSupport

open AndersonAC.S45

lemma lag_restrict_scalarSchur_left_inv {P : Type*} [Fintype P] [DecidableEq P]
    (A : AndersonAC.S45.CMat P) (x : P) (hA : IsUnit A) (ha : A x x ≠ 0) :
    ∀ (v : AndersonAC.S45.survivors x → ℂ) (i : AndersonAC.S45.survivors x),
      (AndersonAC.S45.restrict A⁻¹ (AndersonAC.S45.survivors x) *ᵥ
        (AndersonAC.S45.scalarSchur A x *ᵥ v)) i = v i := by
  classical
  intro v i
  let S := AndersonAC.S45.survivors x
  let R : Type _ := (↑S : Type _)
  let B := AndersonAC.S45.scalarSchur A x
  let q : ℂ := ∑ j : R, A x j.val * v j
  let u : P → ℂ := fun j =>
    if hj : j = x then -(A x x)⁻¹ * q else v ⟨j, by simpa [S, AndersonAC.S45.survivors] using hj⟩
  let z : P → ℂ := A *ᵥ u
  have huR : ∀ j : R, u j.val = v j := by
    intro j
    have hjx : j.val ≠ x := by simpa [S, AndersonAC.S45.survivors] using j.property
    simp [u, hjx]
  have hux : u x = -(A x x)⁻¹ * q := by simp [u]
  have hzx : z x = 0 := by
    dsimp [z]
    rw [Matrix.mulVec_apply_eq_sum, lag_sum_univ_split x (fun j => A x j * u j)]
    have hsumR : (∑ j : R, A x j.val * u j.val) = q := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [q, huR j]
    rw [hsumR, hux]
    field_simp [ha]
    ring
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hPA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hPz : A⁻¹ *ᵥ z = u := by
    calc
      A⁻¹ *ᵥ z = A⁻¹ *ᵥ (A *ᵥ u) := rfl
      _ = (A⁻¹ * A) *ᵥ u := by rw [← Matrix.mulVec_mulVec]
      _ = u := by rw [hPA]; simp
  have hsch := lag_scalarSchur_mulVec_eq A x u z (by rfl) ha
  have hvec : (fun j : R => u j.val) = v := funext huR
  have hBz : B *ᵥ v = fun j : R => z j.val := by
    funext j
    have hj := hsch j
    rw [hvec, hzx] at hj
    simp only [mul_zero, sub_zero] at hj
    change (AndersonAC.S45.scalarSchur A x *ᵥ v) j = z j.val
    simpa [B] using hj
  have hfull : (fun j : P => if hj : j ∈ S then (B *ᵥ v) ⟨j, hj⟩ else 0) = z := by
    funext j
    by_cases hj : j ∈ S
    · simp [hBz, hj]
    · have hjx : j = x := by simpa [S, AndersonAC.S45.survivors] using hj
      subst j
      simp [hzx, hj]
  calc
    (AndersonAC.S45.restrict A⁻¹ S *ᵥ (B *ᵥ v)) i =
        (A⁻¹ *ᵥ (fun j : P => if hj : j ∈ S then (B *ᵥ v) ⟨j, hj⟩ else 0)) i.val :=
      lag_restrict_mulVec_apply S A⁻¹ (B *ᵥ v) i
    _ = (A⁻¹ *ᵥ z) i.val := by rw [hfull]
    _ = u i.val := by rw [hPz]
    _ = v i := huR i

theorem lag_delete_A_update {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (x : P) (ξ : ℝ) (ht : 0 < t)
    (ha : 1 - s.K t x x ≠ 0)
    (hden : 1 + ((ξ : ℂ) + t * s.r x) * s.g x x ≠ 0) :
    1 - (AndersonAC.S45.deleteState t s x ξ).K t =
      AndersonAC.S45.scalarSchur (1 - s.K t) x -
        AndersonAC.S45.restrict (AndersonAC.S45.Jinc t s x ξ)
          (AndersonAC.S45.survivors x) := by
  let α : ℂ := (Real.sqrt t : ℂ)
  let c : ℂ := (ξ : ℂ) + t * s.r x
  let d : ℂ := 1 + c * s.g x x
  let a : ℂ := 1 - α ^ 2 * s.g x x ^ 2
  let A : AndersonAC.S45.CMat P := 1 - s.K t
  have hα : α ≠ 0 := by
    dsimp [α]
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 ht))
  have hd : d ≠ 0 := by simpa [d, c] using hden
  have hKentry (u v : P) : s.K t u v = α ^ 2 * s.g u v ^ 2 := by
    simp [AndersonAC.S45.State.K, AndersonAC.S45.State.h,
      AndersonAC.Blueprint.entrywiseSquare, Pi.smul_apply, smul_eq_mul, α]
    ring
  have hh (u v : P) : s.h t u v = α * s.g u v := by
    simp [AndersonAC.S45.State.h, Pi.smul_apply, smul_eq_mul, α]
  have hAentry (u v : P) : A u v = (if u = v then 1 else 0) - α ^ 2 * s.g u v ^ 2 := by
    simp [A, Matrix.sub_apply, Matrix.one_apply, hKentry]
  have hAxx : A x x = a := by simp [a, hAentry]
  have haA : A x x ≠ 0 := by simpa [A, Matrix.one_apply] using ha
  have ha' : a ≠ 0 := by simpa [hAxx] using haA
  ext i j
  have hix : (i.val : P) ≠ x := by simpa [AndersonAC.S45.survivors] using i.property
  have hxj : x ≠ (j.val : P) := by
    have hjx : (j.val : P) ≠ x := by simpa [AndersonAC.S45.survivors] using j.property
    exact hjx.symm
  let δ : ℂ := if i.val = j.val then 1 else 0
  have hAij : A i.val j.val = δ - α ^ 2 * s.g i.val j.val ^ 2 := by
    simpa [δ] using hAentry i.val j.val
  have hAix : A i.val x = -(α ^ 2 * s.g i.val x ^ 2) := by
    rw [hAentry]
    simp [hix]
  have hAxj : A x j.val = -(α ^ 2 * s.g x j.val ^ 2) := by
    rw [hAentry]
    simp [hxj]
  have hQ : AndersonAC.S45.scalarSchur A x i j =
      δ - α ^ 2 * s.g i.val j.val ^ 2 -
        α ^ 4 * s.g i.val x ^ 2 * s.g x j.val ^ 2 / a := by
    unfold AndersonAC.S45.scalarSchur
    rw [hAij, hAix, hAxx, hAxj]
    dsimp [δ]
    ring
  have hJ : (AndersonAC.S45.restrict (AndersonAC.S45.Jinc t s x ξ)
      (AndersonAC.S45.survivors x)) i j =
      -2 * AndersonAC.S45.gamma t s x ξ * (α * s.g i.val x) *
          (α * s.g i.val j.val) * (α * s.g x j.val) +
        (AndersonAC.S45.gamma t s x ξ ^ 2 - a⁻¹) *
          (α ^ 2 * s.g i.val x ^ 2) * (α ^ 2 * s.g x j.val ^ 2) := by
    change AndersonAC.S45.Jinc t s x ξ i.val j.val = _
    simp only [AndersonAC.S45.Jinc, AndersonAC.S45.pad, i.property, j.property]
    rw [hh i.val x, hh i.val j.val, hh x j.val,
      hKentry i.val x, hKentry x j.val, hKentry x x]
    simp [a]
  have hKnew : (AndersonAC.S45.deleteState t s x ξ).K t i j =
      α ^ 2 * (s.g i.val j.val - c * s.g i.val x * s.g x j.val / d) ^ 2 := by
    change ((Real.sqrt t : ℂ) * (AndersonAC.S45.deleteState t s x ξ).g i j) ^ 2 = _
    simp [AndersonAC.S45.deleteState, α, c, d]
    ring
  have hden' : α * d ≠ 0 := mul_ne_zero hα hd
  calc
    (1 - (AndersonAC.S45.deleteState t s x ξ).K t) i j =
        δ - α ^ 2 * (s.g i.val j.val - c * s.g i.val x * s.g x j.val / d) ^ 2 := by
          simp [Matrix.sub_apply, Matrix.one_apply, hKnew, δ]
    _ = (AndersonAC.S45.scalarSchur A x i j) -
        (AndersonAC.S45.restrict (AndersonAC.S45.Jinc t s x ξ)
          (AndersonAC.S45.survivors x) i j) := by
          rw [hQ, hJ]
          dsimp [AndersonAC.S45.gamma, c, d, a, α]
          have hroot : (Real.sqrt t : ℂ) ≠ 0 := by simpa [α] using hα
          have hγden : (Real.sqrt t : ℂ) *
              (1 + ((ξ : ℂ) + t * s.r x) * s.g x x) ≠ 0 := mul_ne_zero hroot hden
          field_simp [hd, ha', hroot, hγden]
          ring
    _ = (AndersonAC.S45.scalarSchur A x -
        AndersonAC.S45.restrict (AndersonAC.S45.Jinc t s x ξ)
          (AndersonAC.S45.survivors x)) i j := by
          simp [Matrix.sub_apply]

lemma lagJinc_rowSum_bound {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (x : P) (ξ : ℝ)
    (R M G I : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hG : 0 ≤ G) (hI : 0 ≤ I)
    (hrow : ∀ i, ∑ j, ‖s.h t i j‖ ^ 2 ≤ R)
    (hmax : ∀ i j, ‖s.h t i j‖ ≤ M)
    (hgamma : ‖AndersonAC.S45.gamma t s x ξ‖ ≤ G)
    (hinv : ‖(1 - s.K t x x)⁻¹‖ ≤ I) :
    ∀ i, ∑ j ∈ AndersonAC.S45.survivors x, ‖AndersonAC.S45.Jinc t s x ξ i j‖ ≤
      2 * G * M * R + (G ^ 2 + I) * M ^ 2 * R := by
  have hη : ‖(AndersonAC.S45.gamma t s x ξ) ^ 2 -
      (1 - s.K t x x)⁻¹‖ ≤ G ^ 2 + I := by
    calc
      _ ≤ ‖(AndersonAC.S45.gamma t s x ξ) ^ 2‖ +
          ‖(1 - s.K t x x)⁻¹‖ := norm_sub_le _ _
      _ = ‖AndersonAC.S45.gamma t s x ξ‖ ^ 2 +
          ‖(1 - s.K t x x)⁻¹‖ := by rw [norm_pow]
      _ ≤ G ^ 2 + I := add_le_add
        ((sq_le_sq₀ (norm_nonneg _) hG).mpr hgamma) hinv
  intro i
  have hCS : ∑ j, ‖s.h t i j‖ * ‖s.h t x j‖ ≤ R := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => ‖s.h t i j‖) (fun j => ‖s.h t x j‖)
    have hsq : (∑ j, ‖s.h t i j‖ * ‖s.h t x j‖) ^ 2 ≤ R ^ 2 := by
      calc
        _ ≤ (∑ j, ‖s.h t i j‖ ^ 2) * ∑ j, ‖s.h t x j‖ ^ 2 := hcs
        _ ≤ R * R := mul_le_mul (hrow i) (hrow x)
          (Finset.sum_nonneg fun j _ => sq_nonneg _) hR
        _ = R ^ 2 := by ring
    have hsumNonneg : 0 ≤ ∑ j, ‖s.h t i j‖ * ‖s.h t x j‖ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    exact (sq_le_sq₀ hsumNonneg hR).mp hsq
  have hKi : ‖s.K t i x‖ ≤ M ^ 2 := by
    simp [AndersonAC.S45.State.K, AndersonAC.Blueprint.entrywiseSquare, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax i x) 2
  have hKxj : ∀ j, ‖s.K t x j‖ ≤ ‖s.h t x j‖ ^ 2 := by
    intro j
    simp [AndersonAC.S45.State.K, AndersonAC.Blueprint.entrywiseSquare, norm_pow]
  have hlinCoeff : ‖(-2 : ℂ) * AndersonAC.S45.gamma t s x ξ‖ ≤ 2 * G := by
    simpa using (mul_le_mul_of_nonneg_left hgamma (by norm_num : 0 ≤ (2 : ℝ)))
  by_cases hix : i = x
  · simp [AndersonAC.S45.Jinc, AndersonAC.S45.pad,
      AndersonAC.S45.survivors, hix]
    positivity
  · have hJformula : ∀ j ∈ AndersonAC.S45.survivors x,
        AndersonAC.S45.Jinc t s x ξ i j =
          (-2 * AndersonAC.S45.gamma t s x ξ) * s.h t i x * s.h t i j * s.h t x j +
          ((AndersonAC.S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹) *
            s.K t i x * s.K t x j := by
      intro j hj
      have hjx : j ≠ x := by simpa [AndersonAC.S45.survivors] using hj
      simp [AndersonAC.S45.Jinc, AndersonAC.S45.pad,
        AndersonAC.S45.survivors, hix, hjx]
    have hpoint : ∀ j ∈ AndersonAC.S45.survivors x,
        ‖AndersonAC.S45.Jinc t s x ξ i j‖ ≤
          (2 * G) * M * (‖s.h t i j‖ * ‖s.h t x j‖) +
            (G ^ 2 + I) * M ^ 2 * ‖s.h t x j‖ ^ 2 := by
      intro j hj
      have hformula := hJformula j hj
      have hlin : ‖(-2 : ℂ) * AndersonAC.S45.gamma t s x ξ‖ *
          ‖s.h t i x‖ * ‖s.h t i j‖ * ‖s.h t x j‖ ≤
          (2 * G) * M * (‖s.h t i j‖ * ‖s.h t x j‖) := by
        have hmain : ‖(-2 : ℂ) * AndersonAC.S45.gamma t s x ξ‖ *
            ‖s.h t i x‖ ≤ 2 * G * M := by
          calc
            _ ≤ (2 * G) * ‖s.h t i x‖ :=
              mul_le_mul_of_nonneg_right hlinCoeff (norm_nonneg _)
            _ ≤ 2 * G * M := mul_le_mul_of_nonneg_left (hmax i x) (by positivity)
        calc
          _ = (‖(-2 : ℂ) * AndersonAC.S45.gamma t s x ξ‖ * ‖s.h t i x‖) *
              (‖s.h t i j‖ * ‖s.h t x j‖) := by ring
          _ ≤ ((2 * G) * M) * (‖s.h t i j‖ * ‖s.h t x j‖) :=
            mul_le_mul_of_nonneg_right hmain
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = _ := by ring
      have hquad : ‖(AndersonAC.S45.gamma t s x ξ) ^ 2 -
          (1 - s.K t x x)⁻¹‖ * ‖s.K t i x‖ * ‖s.K t x j‖ ≤
          (G ^ 2 + I) * M ^ 2 * ‖s.h t x j‖ ^ 2 := by
        have hηKi : ‖(AndersonAC.S45.gamma t s x ξ) ^ 2 -
            (1 - s.K t x x)⁻¹‖ * ‖s.K t i x‖ ≤ (G ^ 2 + I) * M ^ 2 := by
          calc
            _ ≤ (G ^ 2 + I) * ‖s.K t i x‖ :=
              mul_le_mul_of_nonneg_right hη (norm_nonneg _)
            _ ≤ (G ^ 2 + I) * M ^ 2 :=
              mul_le_mul_of_nonneg_left hKi (add_nonneg (sq_nonneg G) hI)
        calc
          _ ≤ ((G ^ 2 + I) * M ^ 2) * ‖s.K t x j‖ :=
            mul_le_mul_of_nonneg_right hηKi (norm_nonneg _)
          _ ≤ (G ^ 2 + I) * M ^ 2 * ‖s.h t x j‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hKxj j)
              (mul_nonneg (add_nonneg (sq_nonneg G) hI) (sq_nonneg M))
      calc
        ‖AndersonAC.S45.Jinc t s x ξ i j‖ ≤
            ‖(-2 : ℂ) * AndersonAC.S45.gamma t s x ξ‖ * ‖s.h t i x‖ *
              ‖s.h t i j‖ * ‖s.h t x j‖ +
            ‖(AndersonAC.S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹‖ *
              ‖s.K t i x‖ * ‖s.K t x j‖ := by
          rw [hformula]
          calc
            ‖(-2 * AndersonAC.S45.gamma t s x ξ) * s.h t i x * s.h t i j * s.h t x j +
                ((AndersonAC.S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹) *
                  s.K t i x * s.K t x j‖ ≤
              ‖(-2 * AndersonAC.S45.gamma t s x ξ) * s.h t i x * s.h t i j * s.h t x j‖ +
                ‖((AndersonAC.S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹) *
                  s.K t i x * s.K t x j‖ := norm_add_le _ _
            _ = _ := by simp [mul_assoc]
        _ ≤ _ := add_le_add hlin hquad
    have hSubRows :
        (∑ j ∈ AndersonAC.S45.survivors x,
          ((2 * G) * M * (‖s.h t i j‖ * ‖s.h t x j‖) +
            (G ^ 2 + I) * M ^ 2 * ‖s.h t x j‖ ^ 2)) ≤
        ∑ j, ((2 * G) * M * (‖s.h t i j‖ * ‖s.h t x j‖) +
          (G ^ 2 + I) * M ^ 2 * ‖s.h t x j‖ ^ 2) :=
      sum_subset_univ_le (AndersonAC.S45.survivors x) _ (fun j => by positivity)
    calc
      ∑ j ∈ AndersonAC.S45.survivors x, ‖AndersonAC.S45.Jinc t s x ξ i j‖ ≤
          ∑ j ∈ AndersonAC.S45.survivors x,
            ((2 * G) * M * (‖s.h t i j‖ * ‖s.h t x j‖) +
              (G ^ 2 + I) * M ^ 2 * ‖s.h t x j‖ ^ 2) :=
        Finset.sum_le_sum fun j hj => hpoint j hj
      _ ≤ ∑ j, ((2 * G) * M * (‖s.h t i j‖ * ‖s.h t x j‖) +
          (G ^ 2 + I) * M ^ 2 * ‖s.h t x j‖ ^ 2) := hSubRows
      _ = (∑ j, (2 * G) * M * (‖s.h t i j‖ * ‖s.h t x j‖)) +
          ∑ j, (G ^ 2 + I) * M ^ 2 * ‖s.h t x j‖ ^ 2 := Finset.sum_add_distrib
      _ ≤ 2 * G * M * R + (G ^ 2 + I) * M ^ 2 * R := by
        apply add_le_add
        · calc
            _ = (2 * G * M) * ∑ j, ‖s.h t i j‖ * ‖s.h t x j‖ := by rw [← Finset.mul_sum]
            _ ≤ (2 * G * M) * R :=
              mul_le_mul_of_nonneg_left hCS (mul_nonneg (by positivity) hM)
            _ = 2 * G * M * R := by ring
        · calc
            _ = ((G ^ 2 + I) * M ^ 2) * ∑ j, ‖s.h t x j‖ ^ 2 := by rw [← Finset.mul_sum]
            _ ≤ ((G ^ 2 + I) * M ^ 2) * R :=
              mul_le_mul_of_nonneg_left (hrow x)
                (mul_nonneg (add_nonneg (sq_nonneg G) hI) (sq_nonneg M))
            _ = (G ^ 2 + I) * M ^ 2 * R := by ring

lemma lagJApply_eq_Jinc {P : Type*} [Fintype P] [DecidableEq P]
    (t : ℝ) (s : AndersonAC.S45.State P) (x : P) (ξ : ℝ)
    (W : P → P → ℂ) (i : P) :
    (AndersonAC.S45.Jinc t s x ξ *ᵥ fun j => W j x) i =
      lagJApply (s.h t)
        (fun _ => -2 * AndersonAC.S45.gamma t s x ξ)
        (fun _ => (AndersonAC.S45.gamma t s x ξ) ^ 2 -
          (1 - s.K t x x)⁻¹) W i x := by
  classical
  change (∑ j, AndersonAC.S45.Jinc t s x ξ i j * W j x) = _
  by_cases hi : i = x
  · simp [lagJApply, lagJLinear, lagJQuadratic, AndersonAC.S45.Jinc,
      AndersonAC.S45.pad, AndersonAC.S45.survivors, AndersonAC.S45.State.K,
      AndersonAC.Blueprint.entrywiseSquare, hi]
  · simp [lagJApply, lagJLinear, lagJQuadratic, AndersonAC.S45.Jinc,
      AndersonAC.S45.pad, AndersonAC.S45.survivors, AndersonAC.S45.State.K,
      AndersonAC.Blueprint.entrywiseSquare, hi]
    have hdist :
        (∑ j, if j = x then 0 else W j x *
          (-2 * (AndersonAC.S45.gamma t s x ξ *
            (s.h t x j * (s.h t i x * s.h t i j))) +
          (AndersonAC.S45.gamma t s x ξ ^ 2 - (1 - s.h t x x ^ 2)⁻¹) *
            (s.h t x j ^ 2 * s.h t i x ^ 2))) =
        (∑ j, if j = x then 0 else W j x *
          (-2 * (AndersonAC.S45.gamma t s x ξ *
            (s.h t x j * (s.h t i x * s.h t i j))))) +
        (∑ j, if j = x then 0 else W j x *
          ((AndersonAC.S45.gamma t s x ξ ^ 2 - (1 - s.h t x x ^ 2)⁻¹) *
            (s.h t x j ^ 2 * s.h t i x ^ 2))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjx : j = x <;> simp [hjx, mul_add]
    have hlin :
        (∑ j, if j = x then 0 else W j x *
          (-2 * (AndersonAC.S45.gamma t s x ξ *
            (s.h t x j * (s.h t i x * s.h t i j))))) =
        -2 * (AndersonAC.S45.gamma t s x ξ *
          (s.h t i x * ∑ j, if j = x then 0 else
            W j x * (s.h t x j * s.h t i j))) := by
      calc
        _ = ∑ j, if j = x then 0 else
            (-2 * (AndersonAC.S45.gamma t s x ξ * s.h t i x)) *
              (W j x * (s.h t x j * s.h t i j)) := by
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hjx : j = x <;> simp [hjx] <;> ring
        _ = (-2 * (AndersonAC.S45.gamma t s x ξ * s.h t i x)) *
            ∑ j, if j = x then 0 else W j x * (s.h t x j * s.h t i j) :=
              sum_ite_mul_left x _ _
        _ = _ := by ring
    have hquad :
        (∑ j, if j = x then 0 else W j x *
          ((AndersonAC.S45.gamma t s x ξ ^ 2 - (1 - s.h t x x ^ 2)⁻¹) *
            (s.h t x j ^ 2 * s.h t i x ^ 2))) =
        (AndersonAC.S45.gamma t s x ξ ^ 2 - (1 - s.h t x x ^ 2)⁻¹) *
          (s.h t i x ^ 2 * ∑ j, if j = x then 0 else W j x * s.h t x j ^ 2) := by
      calc
        _ = ∑ j, if j = x then 0 else
            ((AndersonAC.S45.gamma t s x ξ ^ 2 - (1 - s.h t x x ^ 2)⁻¹) *
              s.h t i x ^ 2) * (W j x * s.h t x j ^ 2) := by
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hjx : j = x <;> simp [hjx] <;> ring
        _ = ((AndersonAC.S45.gamma t s x ξ ^ 2 - (1 - s.h t x x ^ 2)⁻¹) *
            s.h t i x ^ 2) * ∑ j, if j = x then 0 else W j x * s.h t x j ^ 2 :=
              sum_ite_mul_left x _ _
        _ = _ := by ring
    have hlinOrder :
        (∑ j, if j = x then 0 else W j x *
          (s.h t x j * s.h t i j)) =
        ∑ j, if j = x then 0 else s.h t i j * s.h t x j * W j x := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjx : j = x <;> simp [hjx] <;> ring
    have hquadOrder :
        (∑ j, if j = x then 0 else W j x * s.h t x j ^ 2) =
        ∑ j, if j = x then 0 else s.h t x j ^ 2 * W j x := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjx : j = x <;> simp [hjx] <;> ring
    calc
      (∑ x_1,
        if x_1 = x then 0 else
          (-(2 * AndersonAC.S45.gamma t s x ξ * s.h t i x * s.h t i x_1 * s.h t x x_1) +
            (AndersonAC.S45.gamma t s x ξ ^ 2 - (1 - s.h t x x ^ 2)⁻¹) *
              s.h t i x ^ 2 * s.h t x x_1 ^ 2) * W x_1 x) =
        ∑ j, if j = x then 0 else W j x *
          (-2 * (AndersonAC.S45.gamma t s x ξ *
            (s.h t x j * (s.h t i x * s.h t i j))) +
          (AndersonAC.S45.gamma t s x ξ ^ 2 - (1 - s.h t x x ^ 2)⁻¹) *
            (s.h t x j ^ 2 * s.h t i x ^ 2)) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hjx : j = x
        · simp [hjx]
        · simp [hjx]
          ring
      _ = _ := hdist
      _ = _ := by rw [hlin, hquad, hlinOrder, hquadOrder]; ring

lemma lagJ_inner_linear_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (h : AndersonAC.S45.CMat P) (W : P → P → ℂ) (R : ℝ) (i x : P)
    (hrow : ∀ k, ∑ j, ‖h k j‖ ^ 2 ≤ R) :
    ‖∑ j, (if j = x then 0 else h i j * h x j * W j x)‖ ^ 2 ≤
      R * ∑ j, ‖h i j‖ ^ 2 * ‖W j x‖ ^ 2 := by
  let f : P → ℝ := fun j => ‖h x j‖
  let g : P → ℝ := fun j => ‖h i j‖ * ‖W j x‖
  have hterms : ∀ j, ‖if j = x then (0 : ℂ) else h i j * h x j * W j x‖ ≤
      f j * g j := by
    intro j
    by_cases hj : j = x
    · simp [hj]
      positivity
    · calc
        ‖if j = x then (0 : ℂ) else h i j * h x j * W j x‖ = f j * g j := by
          simp [hj, f, g]
          ring
        _ ≤ _ := le_rfl
  have hsum : ‖∑ j, (if j = x then 0 else h i j * h x j * W j x)‖ ≤
      ∑ j, f j * g j := by
    calc
      _ ≤ ∑ j, ‖if j = x then (0 : ℂ) else h i j * h x j * W j x‖ := norm_sum_le _ _
      _ ≤ ∑ j, f j * g j := Finset.sum_le_sum fun j _ => hterms j
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hf : ∑ j, f j ^ 2 ≤ R := by simpa [f] using hrow x
  have hgsq : ∑ j, g j ^ 2 = ∑ j, ‖h i j‖ ^ 2 * ‖W j x‖ ^ 2 := by
    simp [g, mul_pow]
  have hgnonneg : 0 ≤ ∑ j, g j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcs' : (∑ j, f j * g j) ^ 2 ≤
      R * ∑ j, ‖h i j‖ ^ 2 * ‖W j x‖ ^ 2 := by
    calc
      (∑ j, f j * g j) ^ 2 ≤ (∑ j, f j ^ 2) * ∑ j, g j ^ 2 := hcs
      _ ≤ R * ∑ j, g j ^ 2 := mul_le_mul_of_nonneg_right hf hgnonneg
      _ = R * ∑ j, ‖h i j‖ ^ 2 * ‖W j x‖ ^ 2 := by rw [hgsq]
  have hsumNonneg : 0 ≤ ∑ j, f j * g j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact ((sq_le_sq₀ (norm_nonneg _) hsumNonneg).mpr hsum).trans hcs'

lemma lagJLinear_array_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (h : AndersonAC.S45.CMat P) (c : P → ℂ)
    (W : P → P → ℂ) (R M D A : ℝ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hmax : ∀ i j, ‖h i j‖ ^ 2 ≤ M)
    (hcoef : ∀ x, ‖c x‖ ≤ A)
    (hW : ∀ j, ∑ x ∈ S, ‖W j x‖ ^ 2 ≤ D) :
    ∀ i, ∑ x ∈ S, ‖lagJLinear h c W i x‖ ^ 2 ≤ A ^ 2 * M * R ^ 2 * D := by
  intro i
  let F : P → P → ℝ := fun k j => ‖h k j‖ ^ 2
  have hlinear : ∀ x ∈ S, ‖lagJLinear h c W i x‖ ^ 2 ≤
      A ^ 2 * M * R * ∑ j, F i j * ‖W j x‖ ^ 2 := by
    intro x hx
    by_cases hix : i = x
    · simp [lagJLinear, hix]
      positivity
    · have hinner := lagJ_inner_linear_sq_le h W R i x hrow
      have hc2 : ‖c x‖ ^ 2 ≤ A ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hA).mpr (hcoef x)
      have hix2 : ‖h i x‖ ^ 2 ≤ M := hmax i x
      have hval : ‖c x * h i x *
          (∑ j, if j = x then 0 else h i j * h x j * W j x)‖ ^ 2 ≤
          A ^ 2 * M * (R * ∑ j, ‖h i j‖ ^ 2 * ‖W j x‖ ^ 2) := by
        calc
          _ = ‖c x‖ ^ 2 * ‖h i x‖ ^ 2 *
              ‖∑ j, if j = x then 0 else h i j * h x j * W j x‖ ^ 2 := by
                rw [norm_mul, norm_mul]
                ring
          _ ≤ A ^ 2 * M *
              (R * ∑ j, ‖h i j‖ ^ 2 * ‖W j x‖ ^ 2) := by
                gcongr
      simpa [lagJLinear, hix, F, mul_assoc] using hval
  have hcoefNonneg : 0 ≤ A ^ 2 * M * R := by positivity
  calc
    ∑ x ∈ S, ‖lagJLinear h c W i x‖ ^ 2 ≤
        ∑ x ∈ S, A ^ 2 * M * R * ∑ j, F i j * ‖W j x‖ ^ 2 :=
      Finset.sum_le_sum fun x hx => hlinear x hx
    _ = A ^ 2 * M * R * ∑ j, F i j * ∑ x ∈ S, ‖W j x‖ ^ 2 := by
      rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum]
    _ ≤ A ^ 2 * M * R * (R * D) := by
      apply mul_le_mul_of_nonneg_left _ hcoefNonneg
      calc
        ∑ j, F i j * ∑ x ∈ S, ‖W j x‖ ^ 2 ≤ ∑ j, F i j * D := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (hW j) (sq_nonneg _)
        _ = (∑ j, F i j) * D := by rw [← Finset.sum_mul]
        _ ≤ R * D := mul_le_mul_of_nonneg_right (hrow i) hD
    _ = A ^ 2 * M * R ^ 2 * D := by ring

lemma lagJQuadratic_array_sq_le {P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset P) (h : AndersonAC.S45.CMat P) (d : P → ℂ)
    (W : P → P → ℂ) (R H D B : ℝ)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j, ‖h i j‖ ^ 2 ≤ R)
    (hfour : ∀ i, ∑ j, ‖h i j‖ ^ 4 ≤ H)
    (hcoef : ∀ x, ‖d x‖ ≤ B)
    (hW : ∀ j, ∑ x ∈ S, ‖W j x‖ ^ 2 ≤ D) :
    ∀ i, ∑ x ∈ S, ‖lagJQuadratic h d W i x‖ ^ 2 ≤ B ^ 2 * R ^ 2 * H * D := by
  intro i
  let F : P → P → ℝ := fun k j => ‖h k j‖ ^ 2
  have hWpoint : ∀ j x, x ∈ S → ‖W j x‖ ≤ Real.sqrt D := by
    intro j x hx
    have hs : ‖W j x‖ ^ 2 ≤ D := (Finset.single_le_sum
      (fun y hy => sq_nonneg (‖W j y‖)) hx).trans (hW j)
    have hs' : ‖W j x‖ ^ 2 ≤ (Real.sqrt D) ^ 2 := by
      rw [Real.sq_sqrt hD]
      exact hs
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hs'
  have hinner : ∀ x ∈ S,
      ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ ≤ R * Real.sqrt D := by
    intro x hx
    calc
      ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ ≤
          ∑ j, ‖if j = x then 0 else h x j ^ 2 * W j x‖ := norm_sum_le _ _
      _ ≤ ∑ j, F x j * Real.sqrt D := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases hjx : j = x
        · simp [hjx]
          positivity
        · calc
            ‖if j = x then (0 : ℂ) else h x j ^ 2 * W j x‖ =
                F x j * ‖W j x‖ := by
              simp [hjx, F, pow_two]
            _ ≤ F x j * Real.sqrt D :=
              mul_le_mul_of_nonneg_left (hWpoint j x hx) (sq_nonneg _)
      _ = (∑ j, F x j) * Real.sqrt D := by rw [Finset.sum_mul]
      _ ≤ R * Real.sqrt D :=
        mul_le_mul_of_nonneg_right (hrow x) (Real.sqrt_nonneg _)
  have hpoint : ∀ x ∈ S, ‖lagJQuadratic h d W i x‖ ^ 2 ≤
      B ^ 2 * R ^ 2 * D * ‖h i x‖ ^ 4 := by
    intro x hx
    by_cases hix : i = x
    · simp [lagJQuadratic, hix]
      positivity
    · have hd2 : ‖d x‖ ^ 2 ≤ B ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hB).mpr (hcoef x)
      have hinner2 : ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ ^ 2 ≤
          R ^ 2 * D := by
        have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (Real.sqrt_nonneg _))).mpr (hinner x hx)
        rw [mul_pow, Real.sq_sqrt hD] at hsq
        exact hsq
      have hval : ‖d x * h i x ^ 2 *
          (∑ j, if j = x then 0 else h x j ^ 2 * W j x)‖ ^ 2 ≤
          B ^ 2 * R ^ 2 * D * ‖h i x‖ ^ 4 := by
        calc
          _ = ‖d x‖ ^ 2 * ‖h i x‖ ^ 4 *
              ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ ^ 2 := by
                rw [norm_mul, norm_mul, norm_pow]
                ring
          _ ≤ B ^ 2 * R ^ 2 * D * ‖h i x‖ ^ 4 := by
                calc
                  ‖d x‖ ^ 2 * ‖h i x‖ ^ 4 *
                      ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ ^ 2 =
                    ‖d x‖ ^ 2 *
                      (‖h i x‖ ^ 4 *
                        ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ ^ 2) := by ring
                  _ ≤ B ^ 2 *
                      (‖h i x‖ ^ 4 *
                        ‖∑ j, if j = x then 0 else h x j ^ 2 * W j x‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right hd2
                      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))
                  _ ≤ B ^ 2 * (‖h i x‖ ^ 4 * (R ^ 2 * D)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hinner2 (pow_nonneg (norm_nonneg _) _))
                      (sq_nonneg _)
                  _ = B ^ 2 * R ^ 2 * D * ‖h i x‖ ^ 4 := by ring
      simpa [lagJQuadratic, hix] using hval
  have hcoefNonneg : 0 ≤ B ^ 2 * R ^ 2 * D := by positivity
  calc
    ∑ x ∈ S, ‖lagJQuadratic h d W i x‖ ^ 2 ≤
        ∑ x ∈ S, B ^ 2 * R ^ 2 * D * ‖h i x‖ ^ 4 :=
      Finset.sum_le_sum fun x hx => hpoint x hx
    _ = B ^ 2 * R ^ 2 * D * ∑ x ∈ S, ‖h i x‖ ^ 4 := by rw [← Finset.mul_sum]
    _ ≤ B ^ 2 * R ^ 2 * D * H := by
      apply mul_le_mul_of_nonneg_left _ hcoefNonneg
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => by positivity)).trans (hfour i)
    _ = B ^ 2 * R ^ 2 * H * D := by ring


end AndersonAC.AgentS45.LagSupport
