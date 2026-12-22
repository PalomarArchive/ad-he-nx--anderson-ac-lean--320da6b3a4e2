module

public import AndersonAC.S45.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.Monitor
open AndersonAC.S45
/- The variational solver and quadratic identities are extracted from
   Yao Xu, FormDualityProof.lean (Apache 2.0), in a separate namespace
   for the measurable stopping test. -/
private theorem constantKernel_solve {I : Type*} [Fintype I] [DecidableEq I]
    (A : RMat I) (y : I → ℝ) (hA : constantKernel A) (hy : neutral y) :
    ∃ x, A *ᵥ x = y := by
  classical
  by_cases hcard0 : Fintype.card I = 0
  · haveI : IsEmpty I := Fintype.card_eq_zero_iff.mp hcard0
    refine ⟨0, ?_⟩
    ext i
    exact isEmptyElim i
  · haveI : Nonempty I := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard0)
    let n : ℝ := Fintype.card I
    have hn : 0 < n := by dsimp [n]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
    let oneV : I → ℝ := fun _ => 1
    let J : RMat I := fun _ _ => n⁻¹
    let T : RMat I := A + J
    have hJmul (v : I → ℝ) (i : I) :
        (J *ᵥ v) i = (∑ j, v j) / n := by
      simp only [J, Matrix.mulVec, dotProduct, div_eq_mul_inv]
      calc
        (∑ j, n⁻¹ * v j) = ∑ j, v j * n⁻¹ := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = (∑ j, v j) * n⁻¹ := by rw [Finset.sum_mul]
        _ = (∑ j, v j) / n := by rw [div_eq_mul_inv]
    have hJquad (v : I → ℝ) :
        dotProduct v (J *ᵥ v) = (∑ i, v i) ^ 2 / n := by
      rw [show J *ᵥ v = fun _ => (∑ i, v i) / n by
        funext i; exact hJmul v i]
      simp only [dotProduct]
      rw [← Finset.sum_mul]
      ring
    have hJsymm : J.IsSymm := by
      apply Matrix.IsSymm.ext
      intro i j
      rfl
    have hTsymm : T.IsSymm := hA.1.add hJsymm
    have hTpos : T.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      constructor
      · simpa [Matrix.isHermitian_iff_isSymm] using hTsymm
      · intro v hv
        have hqA : 0 ≤ qform A v := hA.2.1 v
        have hqJ : 0 ≤ (∑ i, v i) ^ 2 / n := div_nonneg (sq_nonneg _) hn.le
        have hdecomp : dotProduct v (T *ᵥ v) = qform A v + (∑ i, v i) ^ 2 / n := by
          calc
            dotProduct v (T *ᵥ v) =
                dotProduct v (A *ᵥ v) + dotProduct v (J *ᵥ v) := by
                  simp [T, Matrix.add_mulVec, dotProduct_add]
            _ = qform A v + (∑ i, v i) ^ 2 / n := by
                  rw [← hJquad]
                  simp [qform, dotProduct]
        by_cases hq0 : qform A v = 0
        · obtain ⟨c, hc⟩ := (hA.2.2 v).mp hq0
          have hcne : c ≠ 0 := by
            intro hc0
            apply hv
            funext i
            rw [hc i, hc0]
            rfl
          have hsum : (∑ i, v i) = n * c := by
            calc
              (∑ i, v i) = ∑ i, c := Finset.sum_congr rfl (fun i _ => hc i)
              _ = n * c := by simp [n]
          have hsumne : (∑ i, v i) ≠ 0 := by
            rw [hsum]
            exact mul_ne_zero (ne_of_gt hn) hcne
          change 0 < dotProduct v (T *ᵥ v)
          rw [hdecomp, hq0, zero_add]
          exact div_pos (sq_pos_of_ne_zero hsumne) hn
        · have hqpos : 0 < qform A v := lt_of_le_of_ne hqA (Ne.symm hq0)
          change 0 < dotProduct v (T *ᵥ v)
          rw [hdecomp]
          exact add_pos_of_pos_of_nonneg hqpos hqJ
    have hTunit : IsUnit T := hTpos.isUnit
    have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hTunit
    let z : I → ℝ := T⁻¹ *ᵥ y
    have hz : T *ᵥ z = y := by
      calc
        T *ᵥ z = T *ᵥ (T⁻¹ *ᵥ y) := rfl
        _ = (T * T⁻¹) *ᵥ y := by rw [← Matrix.mulVec_mulVec]
        _ = (1 : RMat I) *ᵥ y := by rw [T.mul_nonsing_inv hTdet]
        _ = y := Matrix.one_mulVec _
    have hAone : A *ᵥ oneV = 0 := by
      have hq0 : qform A oneV = 0 :=
        (hA.2.2 oneV).2 ⟨1, fun _ => rfl⟩
      have hPSD : A.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        exact ⟨by simpa [Matrix.isHermitian_iff_isSymm] using hA.1,
          fun v => by simpa only [qform, dotProduct, star_trivial] using hA.2.1 v⟩
      have hdot : dotProduct oneV (A *ᵥ oneV) = 0 := by
        have hq0' : ∑ i, (A *ᵥ oneV) i = 0 := by simpa [qform, oneV] using hq0
        simpa [dotProduct, oneV] using hq0'
      exact (hPSD.dotProduct_mulVec_zero_iff).mp (by simpa [oneV] using hdot)
    have hsumA : ∑ i, (A *ᵥ z) i = 0 := by
      calc
        (∑ i, (A *ᵥ z) i) = dotProduct oneV (A *ᵥ z) := by simp [dotProduct, oneV]
        _ = dotProduct z (A *ᵥ oneV) := hA.1.dotProduct_mulVec_comm
        _ = 0 := by rw [hAone]; simp [dotProduct]
    have hsumY : ∑ i, y i = 0 := by simpa [neutral] using hy
    have hsumJ : ∑ i, (J *ᵥ z) i = ∑ i, z i := by
      rw [show J *ᵥ z = fun _ => (∑ i, z i) / n by
        funext i; exact hJmul z i]
      simp [n, div_eq_mul_inv]
      field_simp [ne_of_gt hn]
    have hsumZ : ∑ i, z i = 0 := by
      have hzadd : A *ᵥ z + J *ᵥ z = y := by
        simpa [T, Matrix.add_mulVec] using hz
      have hsumEq := congrArg (fun v : I → ℝ => ∑ i, v i) hzadd
      simp only [Pi.add_apply] at hsumEq
      rw [Finset.sum_add_distrib, hsumA, zero_add, hsumJ, hsumY] at hsumEq
      exact hsumEq
    have hJz : J *ᵥ z = 0 := by
      funext i
      rw [hJmul z i, hsumZ]
      simp
    have hsolve : A *ᵥ z = y := by
      have h := hz
      simpa [T, Matrix.add_mulVec, hJz] using h
    exact ⟨z, hsolve⟩

private theorem qform_sub_of_solve {I : Type*} [Fintype I]
    (A : RMat I) (y x f : I → ℝ) (hA : A.IsSymm)
    (hsolve : A *ᵥ x = y) :
    qform A (f - x) = qform A f + qform A x - 2 * dotProduct y f := by
  have hcross : dotProduct x (A *ᵥ f) = dotProduct f y := by
    calc
      dotProduct x (A *ᵥ f) = dotProduct f (A *ᵥ x) :=
        (hA.dotProduct_mulVec_comm).symm
      _ = dotProduct f y := by rw [hsolve]
  have hq : qform A x = dotProduct y x := by
    calc
      qform A x = dotProduct x (A *ᵥ x) := rfl
      _ = dotProduct x y := by rw [hsolve]
      _ = dotProduct y x := dotProduct_comm _ _
  calc
    qform A (f - x) = qform A f - dotProduct f (A *ᵥ x) -
        dotProduct x (A *ᵥ f) + qform A x := by
          calc
            qform A (f - x) =
                ∑ i, (f i - x i) * ((A *ᵥ f) i - (A *ᵥ x) i) := by
                  simp [qform, Matrix.mulVec_sub]
            _ = ∑ i, (f i * (A *ᵥ f) i - f i * (A *ᵥ x) i -
                x i * (A *ᵥ f) i + x i * (A *ᵥ x) i) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
            _ = qform A f - dotProduct f (A *ᵥ x) -
                dotProduct x (A *ᵥ f) + qform A x := by
                  simp [qform, dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = qform A f + qform A x - 2 * dotProduct y f := by
          rw [hsolve, hcross, hq, dotProduct_comm y f]
          ring

private theorem qform_smul_sq {I : Type*} [Fintype I] (A : RMat I)
    (r : ℝ) (v : I → ℝ) : qform A (r • v) = r ^ 2 * qform A v := by
  simp only [qform, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem qform_variational_bound {I : Type*} [Fintype I]
    (A : RMat I) (y x f : I → ℝ) (hA : A.IsSymm)
    (hpos : ∀ v, 0 ≤ qform A v) (hsolve : A *ᵥ x = y) :
    2 * dotProduct y f - qform A f ≤ qform A x := by
  have h := hpos (f - x)
  rw [qform_sub_of_solve A y x f hA hsolve] at h
  nlinarith


variable {I : Type} [Fintype I] [DecidableEq I]

theorem test_le_sup {A : RMat I} {y : I → ℝ} (hA : constantKernel A)
    (hy : neutral y) (f : I → ℝ) :
    2 * dotProduct y f - qform A f ≤ dualForm (qform A) y := by
  obtain ⟨x,hx⟩ := constantKernel_solve A y hA hy
  refine le_csSup ?_ ⟨f,rfl⟩
  refine ⟨qform A x,?_⟩
  rintro a ⟨z,rfl⟩
  exact qform_variational_bound A y x z hA.1 hA.2.1 hx

theorem qform_scale (A : RMat I) (r : ℝ) (v : I → ℝ) :
    qform A (r • v) = r^2 * qform A v := qform_smul_sq A r v

end AndersonAC.Monitor
