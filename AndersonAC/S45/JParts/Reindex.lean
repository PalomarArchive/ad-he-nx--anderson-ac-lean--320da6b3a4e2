module

public import AndersonAC.S45.JParts.Rows

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

/-- Conditional deterministic square-stack half of Lemma 4.7 for the
canonical finite index type. -/
theorem fourth_bounds_stack_fin_of_analyticPrestate
    (hAnalytic : analyticPrestateHypothesis) (C : ℝ) (hC : 1 ≤ C) :
    ∃ C' > 0, ∃ t0 > 0,
      ∀ (n : ℕ) (Ω : Type) [mΩ : MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ)
        (s : AndersonAC.S45.State (Fin n))
        (Λplus Wstar : AndersonAC.S45.Form (Fin n))
        (S cols : Finset (Fin n)) (ξ : Fin n → Ω → ℝ),
        t < t0 → AndersonAC.S45.Prestate t C Λplus Wstar s →
        (∀ x ∈ S, AndersonAC.S45.MomentLaw μ t C (ξ x)) →
        (∀ z : Fin n → ℝ, (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) → ∀ i,
          (∑ x ∈ S,
            |AndersonAC.S45.fourthProxy t s cols i x (z x)| ^ 2) ≤
            C' * AndersonAC.S45.power t AndersonAC.S45.kappa *
              AndersonAC.S45.rowCap t ^ 2) := by
  obtain ⟨A, hApos, tA, htA, hFacts⟩ := hAnalytic C hC
  obtain ⟨G, hGpos, tG, htG, hGamma⟩ :=
    gamma_norm_bound_of_analyticPrestate hAnalytic C hC
  let C' : ℝ := 4 * (16 * G ^ 2 * A + 36 * G ^ 4 + 16 * G ^ 6 * A + G ^ 8)
  let t0 : ℝ := min tA tG
  refine ⟨C', ?_, t0, lt_min htA htG, ?_⟩
  · dsimp [C']
    positivity
  · intro n Ω mΩ μ hμ t s Λplus Wstar S cols ξ htt hPre _hLaw
    intro z hz i
    have ht : 0 < t := hPre.scale.1
    have ht1 : t ≤ 1 := hPre.scale.2.le
    have httA : t < tA := lt_of_lt_of_le htt (min_le_left _ _)
    have httG : t < tG := lt_of_lt_of_le htt (min_le_right _ _)
    have ha := hFacts n t s Λplus Wstar httA hPre
    have hrowsum : ∀ r, (∑ j, s.F t r j) ≤ A := fun r => (ha.1 r).2.2.1
    have hcube : ∀ r, (s.F t ^ 3) r r ≤
        A * AndersonAC.S45.power t AndersonAC.S45.kappa *
          AndersonAC.S45.rowCap t := fun r => ha.2.2 r
    have hrowsq : ∀ r, (∑ j, s.F t r j ^ 2) ≤ AndersonAC.S45.rowCap t := by
      intro r
      have hcap := hPre.row_cap r
      calc
        (∑ j, s.F t r j ^ 2) = ∑ j, ‖s.h t r j‖ ^ 4 := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare]
          ring
        _ = s.fourthRow t Finset.univ r := by
          simp [AndersonAC.S45.State.fourthRow]
        _ ≤ AndersonAC.S45.rowCap t := hcap
    have hFnonneg : ∀ a b, 0 ≤ s.F t a b := by
      intro a b
      simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare]
    have hFsym : (s.F t).IsSymm := by
      apply Matrix.IsSymm.ext
      intro a b
      simp [AndersonAC.S45.State.F, AndersonAC.S45.entryAbsSquare,
        AndersonAC.S45.State.h, Matrix.IsSymm.apply hPre.symmetric a b]
    have hH : 0 ≤ AndersonAC.S45.rowCap t := by
      dsimp [AndersonAC.S45.rowCap, AndersonAC.S45.power]
      exact le_of_lt (Real.rpow_pos_of_pos ht _)
    have hκle1 : AndersonAC.S45.power t AndersonAC.S45.kappa ≤ 1 := by
      exact Real.rpow_le_one ht.le ht1
        (by norm_num [AndersonAC.S45.kappa, AndersonAC.S45.delta])
    have hHleκ : AndersonAC.S45.rowCap t ≤
        AndersonAC.S45.power t AndersonAC.S45.kappa := by
      dsimp [AndersonAC.S45.rowCap, AndersonAC.S45.power]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by
        norm_num [AndersonAC.S45.kappa, AndersonAC.S45.delta])
    have hH2leκ : (AndersonAC.S45.rowCap t) ^ 2 ≤
        AndersonAC.S45.power t AndersonAC.S45.kappa := by
      have hHle1 : AndersonAC.S45.rowCap t ≤ 1 := hHleκ.trans hκle1
      have hκpos : 0 ≤ AndersonAC.S45.power t AndersonAC.S45.kappa :=
        le_of_lt (Real.rpow_pos_of_pos ht _)
      calc
        (AndersonAC.S45.rowCap t) ^ 2 =
            AndersonAC.S45.rowCap t * AndersonAC.S45.rowCap t := by ring
        _ ≤ AndersonAC.S45.power t AndersonAC.S45.kappa *
            AndersonAC.S45.rowCap t :=
              mul_le_mul_of_nonneg_right hHleκ hH
        _ ≤ AndersonAC.S45.power t AndersonAC.S45.kappa * 1 :=
              mul_le_mul_of_nonneg_left hHle1 hκpos
        _ = AndersonAC.S45.power t AndersonAC.S45.kappa := by ring
    have hH3le : (AndersonAC.S45.rowCap t) ^ 3 ≤
        AndersonAC.S45.power t AndersonAC.S45.kappa *
          (AndersonAC.S45.rowCap t) ^ 2 := by
      calc
        (AndersonAC.S45.rowCap t) ^ 3 =
            AndersonAC.S45.rowCap t * (AndersonAC.S45.rowCap t) ^ 2 := by ring
        _ ≤ AndersonAC.S45.power t AndersonAC.S45.kappa *
            (AndersonAC.S45.rowCap t) ^ 2 :=
              mul_le_mul_of_nonneg_right hHleκ (sq_nonneg _)
    have hH4le : (AndersonAC.S45.rowCap t) ^ 4 ≤
        AndersonAC.S45.power t AndersonAC.S45.kappa *
          (AndersonAC.S45.rowCap t) ^ 2 := by
      calc
        (AndersonAC.S45.rowCap t) ^ 4 =
            (AndersonAC.S45.rowCap t) ^ 2 *
              (AndersonAC.S45.rowCap t) ^ 2 := by ring
        _ ≤ AndersonAC.S45.power t AndersonAC.S45.kappa *
            (AndersonAC.S45.rowCap t) ^ 2 :=
              mul_le_mul_of_nonneg_right hH2leκ (sq_nonneg _)
    have hGammaZ : ∀ x ∈ S, ‖AndersonAC.S45.gamma t s x (z x)‖ ≤ G := by
      intro x hx
      exact hGamma n t s Λplus Wstar x (z x) httG hPre (hz x hx)
    have hstack := fourthProxy_square_stack_of_matrix_bounds t s cols S i z G
      (AndersonAC.S45.rowCap t) A
      (A * AndersonAC.S45.power t AndersonAC.S45.kappa *
        AndersonAC.S45.rowCap t) hGpos.le hPre.symmetric hGammaZ hrowsq hrowsum
      (hcube i)
    calc
      (∑ x ∈ S,
        |AndersonAC.S45.fourthProxy t s cols i x (z x)| ^ 2) ≤
          4 * (16 * G ^ 2 * AndersonAC.S45.rowCap t *
                (A * AndersonAC.S45.power t AndersonAC.S45.kappa *
                  AndersonAC.S45.rowCap t) +
              36 * G ^ 4 * (AndersonAC.S45.rowCap t) ^ 3 +
              16 * G ^ 6 * A * (AndersonAC.S45.rowCap t) ^ 3 +
              G ^ 8 * (AndersonAC.S45.rowCap t) ^ 4) := hstack
      _ ≤ C' * AndersonAC.S45.power t AndersonAC.S45.kappa *
            AndersonAC.S45.rowCap t ^ 2 := by
          dsimp [C']
          have hterm2 := mul_le_mul_of_nonneg_left hH3le (by positivity :
            0 ≤ 36 * G ^ 4)
          have hterm3 := mul_le_mul_of_nonneg_left hH3le (by positivity :
            0 ≤ 16 * G ^ 6 * A)
          have hterm4 := mul_le_mul_of_nonneg_left hH4le (by positivity :
            0 ≤ G ^ 8)
          have hsum :
              16 * G ^ 2 * A * AndersonAC.S45.power t AndersonAC.S45.kappa *
                  (AndersonAC.S45.rowCap t) ^ 2 +
                36 * G ^ 4 * (AndersonAC.S45.rowCap t) ^ 3 +
                16 * G ^ 6 * A * (AndersonAC.S45.rowCap t) ^ 3 +
                G ^ 8 * (AndersonAC.S45.rowCap t) ^ 4 ≤
              16 * G ^ 2 * A * AndersonAC.S45.power t AndersonAC.S45.kappa *
                  (AndersonAC.S45.rowCap t) ^ 2 +
                36 * G ^ 4 * (AndersonAC.S45.power t AndersonAC.S45.kappa *
                  (AndersonAC.S45.rowCap t) ^ 2) +
                16 * G ^ 6 * A * (AndersonAC.S45.power t AndersonAC.S45.kappa *
                  (AndersonAC.S45.rowCap t) ^ 2) +
                G ^ 8 * (AndersonAC.S45.power t AndersonAC.S45.kappa *
                  (AndersonAC.S45.rowCap t) ^ 2) := by
            linarith [hterm2, hterm3, hterm4]
          calc
            _ = 4 * (16 * G ^ 2 * A * AndersonAC.S45.power t
                  AndersonAC.S45.kappa * (AndersonAC.S45.rowCap t) ^ 2 +
                36 * G ^ 4 * (AndersonAC.S45.rowCap t) ^ 3 +
                16 * G ^ 6 * A * (AndersonAC.S45.rowCap t) ^ 3 +
                G ^ 8 * (AndersonAC.S45.rowCap t) ^ 4) := by ring
            _ ≤ 4 * (16 * G ^ 2 * A * AndersonAC.S45.power t
                  AndersonAC.S45.kappa * (AndersonAC.S45.rowCap t) ^ 2 +
                36 * G ^ 4 * (AndersonAC.S45.power t AndersonAC.S45.kappa *
                  (AndersonAC.S45.rowCap t) ^ 2) +
                16 * G ^ 6 * A * (AndersonAC.S45.power t AndersonAC.S45.kappa *
                  (AndersonAC.S45.rowCap t) ^ 2) +
                G ^ 8 * (AndersonAC.S45.power t AndersonAC.S45.kappa *
                  (AndersonAC.S45.rowCap t) ^ 2)) := by
                    exact mul_le_mul_of_nonneg_left hsum (by norm_num)
            _ = C' * AndersonAC.S45.power t AndersonAC.S45.kappa *
                AndersonAC.S45.rowCap t ^ 2 := by ring

/-- Pull a form on `P` back to a finite equivalent index type. -/
def formReindex {P Q : Type*} (e : Q ≃ P)
    (Λ : AndersonAC.S45.Form P) : AndersonAC.S45.Form Q :=
  fun y => Λ (y ∘ e.symm)

theorem l1_reindex {P Q : Type*} [Fintype P] [Fintype Q]
    (e : Q ≃ P) (y : Q → ℝ) :
    AndersonAC.S45.l1 (y ∘ e.symm) = AndersonAC.S45.l1 y := by
  unfold AndersonAC.S45.l1
  exact Fintype.sum_equiv e.symm _ _ (fun i => by simp)

theorem l2sq_reindex {P Q : Type*} [Fintype P] [Fintype Q]
    (e : Q ≃ P) (y : Q → ℝ) :
    AndersonAC.S45.l2sq (y ∘ e.symm) = AndersonAC.S45.l2sq y := by
  unfold AndersonAC.S45.l2sq
  exact Fintype.sum_equiv e.symm _ _ (fun i => by simp)

theorem neutral_reindex {P Q : Type*} [Fintype P] [Fintype Q]
    (e : Q ≃ P) (y : Q → ℝ) (hy : AndersonAC.S45.neutral y) :
    AndersonAC.S45.neutral (y ∘ e.symm) := by
  unfold AndersonAC.S45.neutral at *
  calc
    (∑ i : P, (y ∘ e.symm) i) = ∑ i : Q, y i := by
      exact Fintype.sum_equiv e.symm _ _ (fun i => by simp)
    _ = 0 := hy

theorem State.reindex_lag {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (e : Q ≃ P) (s : AndersonAC.S45.State P)
    (t : ℝ) (i : Q) :
    (State.reindex e s).lag t i = s.lag t (e i) := by
  change (((1 - (State.reindex e s).K t)⁻¹) *ᵥ
      (State.reindex e s).rawLag) i =
    (((1 - s.K t)⁻¹) *ᵥ s.rawLag) (e i)
  rw [State.reindex_K]
  have hmat : 1 - (s.K t).submatrix e e = (1 - s.K t).submatrix e e := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [Matrix.submatrix_apply]
    · simp [Matrix.submatrix_apply, hab]
  rw [hmat, Matrix.inv_submatrix_equiv]
  change
    (∑ j : Q, ((1 - s.K t)⁻¹) (e i) (e j) * s.rawLag (e j)) =
      (∑ j : P, ((1 - s.K t)⁻¹) (e i) j * s.rawLag j)
  exact Fintype.sum_equiv e _ _ (fun j => rfl)

theorem State.reindex_F {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (e : Q ≃ P)
    (s : AndersonAC.S45.State P) (t : ℝ) :
    (State.reindex e s).F t = (s.F t).submatrix e e := by
  ext i j
  simp [AndersonAC.S45.State.F, State.reindex_h,
    AndersonAC.S45.entryAbsSquare, Matrix.submatrix_apply]

theorem State.reindex_diagonal_h {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (e : Q ≃ P)
    (s : AndersonAC.S45.State P) (t : ℝ) (i : Q) :
    diagonal ((State.reindex e s).h t i) * (State.reindex e s).h t =
      (diagonal (s.h t (e i)) * s.h t).submatrix e e := by
  have hrow : (State.reindex e s).h t i = (s.h t (e i)) ∘ e := by
    funext j
    rw [State.reindex_h]
    rfl
  rw [hrow, State.reindex_h]
  ext a b
  simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]

theorem fourthProxy_reindex {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (e : Q ≃ P)
    (s : AndersonAC.S45.State P) (t : ℝ) (cols : Finset P)
    (i x : P) (ξ : ℝ) :
    AndersonAC.S45.fourthProxy t (State.reindex e s) (cols.image e.symm)
      (e.symm i) (e.symm x) ξ =
    AndersonAC.S45.fourthProxy t s cols i x ξ := by
  by_cases hix : i = x
  · subst x
    simp [AndersonAC.S45.fourthProxy]
  · have hix' : e.symm i ≠ e.symm x := by
      intro h
      apply hix
      exact e.symm.injective h
    have hentry (a b : Q) :
        (State.reindex e s).h t a b =
          (Real.sqrt t : ℂ) * s.g (e a) (e b) := by
      change (Real.sqrt t : ℂ) • s.g (e a) (e b) = _
      simp [smul_eq_mul]
    have hentryOld (a b : P) :
        s.h t a b = (Real.sqrt t : ℂ) * s.g a b := by
      simp [AndersonAC.S45.State.h, Matrix.smul_apply, smul_eq_mul]
    have hgammaReindex :
        AndersonAC.S45.gamma t (State.reindex e s) (e.symm x) ξ =
          AndersonAC.S45.gamma t s x ξ := by
      simp [State.reindex, AndersonAC.S45.gamma, Equiv.apply_symm_apply]
    unfold AndersonAC.S45.fourthProxy
    rw [if_neg hix, if_neg hix']
    rw [← Finset.image_erase e.symm.injective cols x]
    rw [Finset.sum_image e.symm.injective.injOn]
    apply Finset.sum_congr rfl
    intro j hj
    simp [hentry, hentryOld, hgammaReindex, Equiv.apply_symm_apply,
      Complex.norm_real, Real.norm_eq_abs, smul_eq_mul]

/-- Prestate data is invariant under an equivalence of finite index types. -/
theorem prestate_reindex {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (e : Q ≃ P) (t C : ℝ)
    (Λplus Wstar : AndersonAC.S45.Form P) (s : AndersonAC.S45.State P)
    (hPre : AndersonAC.S45.Prestate t C Λplus Wstar s) :
    AndersonAC.S45.Prestate t C (formReindex e Λplus) (formReindex e Wstar)
      (State.reindex e s) := by
  refine {
    scale := hPre.scale
    broad := ?_
    symmetric := ?_
    ward := ?_
    K_cap := ?_
    invertible := ?_
    kernel := ?_
    row_cap := ?_
    lag_cap := ?_
    sharp := ?_
    fourier := ?_
    dual_fourier := ?_
    volume := ?_ }
  · intro i
    simpa [State.reindex, AndersonAC.S45.State.p] using hPre.broad (e i)
  · apply Matrix.IsSymm.ext
    intro i j
    simpa [State.reindex] using hPre.symmetric.apply (e i) (e j)
  · have hWardEq : s.h t *
        diagonal (fun i => (s.p i : ℂ)) * (s.h t)ᴴ =
          AndersonAC.S45.matrixIm s.g := hPre.ward
    have hw := congrArg (Matrix.reindexRingEquiv ℂ e.symm) hWardEq
    simp only [map_mul] at hw
    simp only [Matrix.coe_reindexRingEquiv, reindex_apply] at hw
    simp only [Equiv.symm_symm] at hw
    have hdiag :
        (diagonal (fun i : P => (s.p i : ℂ))).submatrix e e =
          diagonal (fun i : Q => (s.p (e i) : ℂ)) := by
      exact Matrix.submatrix_diagonal_equiv _ _
    have him :
        (AndersonAC.S45.matrixIm s.g).submatrix e e =
          AndersonAC.S45.matrixIm (State.reindex e s).g := by
      ext i j
      rfl
    rw [hdiag, him] at hw
    change (State.reindex e s).h t *
        diagonal (fun i => ((State.reindex e s).p i : ℂ)) *
          ((State.reindex e s).h t)ᴴ =
      AndersonAC.S45.matrixIm (State.reindex e s).g
    rw [State.reindex_h]
    rw [← Matrix.conjTranspose_submatrix] at hw
    exact hw
  · calc
      ‖(State.reindex e s).K t‖ = ‖(s.K t).submatrix e e‖ := by rw [State.reindex_K]
      _ = ‖s.K t‖ := norm_submatrix_equiv e (s.K t)
      _ ≤ 1 / 2 := hPre.K_cap
  · have hunit : IsUnit ((1 - s.K t).submatrix e e) :=
      (Matrix.isUnit_submatrix_equiv e e).2 hPre.invertible
    have hmatrix : 1 - (State.reindex e s).K t = (1 - s.K t).submatrix e e := by
      rw [State.reindex_K]
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply]
    rw [hmatrix]
    exact hunit
  · refine ⟨?_, ?_, ?_⟩
    · rw [State.reindex_D]
      apply Matrix.IsSymm.ext
      intro i j
      exact hPre.kernel.1.apply (e i) (e j)
    · intro f
      rw [State.reindex_D, qform_submatrix]
      exact hPre.kernel.2.1 (f ∘ e.symm)
    · intro f
      rw [State.reindex_D, qform_submatrix]
      constructor
      · intro hf
        obtain ⟨a, ha⟩ := (hPre.kernel.2.2 (f ∘ e.symm)).1 hf
        refine ⟨a, ?_⟩
        intro i
        simpa using ha (e i)
      · rintro ⟨a, ha⟩
        apply (hPre.kernel.2.2 (f ∘ e.symm)).2
        refine ⟨a, ?_⟩
        intro p
        simpa using ha (e.symm p)
  · intro i
    rw [State.reindex_fourthRow]
    exact hPre.row_cap (e i)
  · intro i
    rw [State.reindex_lag]
    exact hPre.lag_cap (e i)
  · intro y hy
    have hneutral := neutral_reindex e y hy
    have hX : (State.reindex e s).X t y = s.X t (y ∘ e.symm) := by
      unfold AndersonAC.S45.State.X
      rw [State.reindex_D]
      exact dualForm_submatrix e (s.D t) y
    have hsum :
        (∑ i, y i ^ 2 / (State.reindex e s).p i ^ 2) =
          ∑ i, (y ∘ e.symm) i ^ 2 / s.p i ^ 2 := by
      exact Fintype.sum_equiv e _ _ (fun i => by simp [State.reindex,
        AndersonAC.S45.State.p])
    have hsharp := hPre.sharp (y ∘ e.symm) hneutral
    simpa [formReindex, hX, hsum] using hsharp
  · intro y hy
    have hneutral := neutral_reindex e y hy
    simpa [formReindex, l1_reindex e y, l2sq_reindex e y] using
      hPre.fourier (y ∘ e.symm) hneutral
  · intro y hy
    have hneutral := neutral_reindex e y hy
    simpa [formReindex, l1_reindex e y, l2sq_reindex e y] using
      hPre.dual_fourier (y ∘ e.symm) hneutral
  · simpa [Fintype.card_congr e] using hPre.volume

/-- The gamma pointwise bound transfers from `Fin n` to any finite index
type. -/
theorem gamma_norm_bound_any_of_analyticPrestate
    (hAnalytic : analyticPrestateHypothesis) (C : ℝ) (hC : 1 ≤ C) :
    ∃ G > 0, ∃ t0 > 0,
      ∀ (P : Type) [Fintype P] [DecidableEq P] (t : ℝ)
        (s : AndersonAC.S45.State P) (Λplus Wstar : AndersonAC.S45.Form P)
        (x : P) (ξ : ℝ),
        t < t0 → AndersonAC.S45.Prestate t C Λplus Wstar s →
        |ξ| ≤ C * Real.sqrt t → ‖AndersonAC.S45.gamma t s x ξ‖ ≤ G := by
  obtain ⟨G, hGpos, t0, ht0, hFin⟩ :=
    gamma_norm_bound_of_analyticPrestate hAnalytic C hC
  refine ⟨G, hGpos, t0, ht0, ?_⟩
  intro P instFintype instDecEq t s Λplus Wstar x ξ htt hPre hξ
  let n : ℕ := Fintype.card P
  let e : Fin n ≃ P := (Fintype.equivFin P).symm
  let sFin : AndersonAC.S45.State (Fin n) := State.reindex e s
  let ΛFin : AndersonAC.S45.Form (Fin n) := formReindex e Λplus
  let WFin : AndersonAC.S45.Form (Fin n) := formReindex e Wstar
  have hPreFin : AndersonAC.S45.Prestate t C ΛFin WFin sFin := by
    simpa [sFin, ΛFin, WFin] using prestate_reindex e t C Λplus Wstar s hPre
  have hBound := hFin n t sFin ΛFin WFin (e.symm x) ξ htt hPreFin hξ
  simpa [sFin, gamma_reindex] using hBound

/-- The small scalar gamma mean bound also transfers to arbitrary finite
index types. -/
theorem gamma_mean_bound_any_of_analyticPrestate
    (hAnalytic : analyticPrestateHypothesis) (C : ℝ) (hC : 1 ≤ C) :
    ∃ M > 0, ∃ t0 > 0,
      ∀ (P Ω : Type) [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ)
        (s : AndersonAC.S45.State P) (Λplus Wstar : AndersonAC.S45.Form P)
        (x : P) (ξ : Ω → ℝ),
        t < t0 → AndersonAC.S45.Prestate t C Λplus Wstar s →
        AndersonAC.S45.MomentLaw μ t C ξ →
        ‖(∫ ω, AndersonAC.S45.gamma t s x (ξ ω) ∂μ)‖ ≤
          M * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta := by
  obtain ⟨A, hApos, tA, htA, hFacts⟩ := hAnalytic C hC
  let C₁ : ℝ := 2 * C + A
  have hC₁ : 1 ≤ C₁ := by dsimp [C₁]; linarith
  have hC_le : C ≤ C₁ := by dsimp [C₁]; linarith
  obtain ⟨G, hGpos, tG, htG, hGamma⟩ :=
    AndersonAC.AgentS45.gamma_moments_proof C₁ hC₁
  let M : ℝ := G + A
  refine ⟨M, ?_, min tA tG, lt_min htA htG, ?_⟩
  · dsimp [M]
    positivity
  · intro P Ω instFintype instDecEq mΩ μ instProb t s Λplus Wstar x ξ
      htt hPre hLaw
    have ht : 0 < t := hPre.scale.1
    have ht1 : t ≤ 1 := hPre.scale.2.le
    have httA : t < tA := lt_of_lt_of_le htt (min_le_left _ _)
    have httG : t < tG := lt_of_lt_of_le htt (min_le_right _ _)
    let n : ℕ := Fintype.card P
    let e : Fin n ≃ P := (Fintype.equivFin P).symm
    let sFin : AndersonAC.S45.State (Fin n) := State.reindex e s
    let ΛFin : AndersonAC.S45.Form (Fin n) := formReindex e Λplus
    let WFin : AndersonAC.S45.Form (Fin n) := formReindex e Wstar
    have hPreFin : AndersonAC.S45.Prestate t C ΛFin WFin sFin := by
      simpa [sFin, ΛFin, WFin] using prestate_reindex e t C Λplus Wstar s hPre
    have hFactsFin := hFacts n t sFin ΛFin WFin httA hPreFin
    have hrawFin : ‖sFin.rawLag (e.symm x)‖ ≤
        A * AndersonAC.S45.power t AndersonAC.S45.beta :=
      (hFactsFin.1 (e.symm x)).1
    have hraw : ‖s.rawLag x‖ ≤ A * AndersonAC.S45.power t AndersonAC.S45.beta := by
      have hrawEq : sFin.rawLag (e.symm x) = s.rawLag x := by
        simp [sFin, State.reindex, AndersonAC.S45.State.rawLag,
          Equiv.apply_symm_apply]
      rw [hrawEq] at hrawFin
      exact hrawFin
    have hr : ‖s.r x‖ ≤ C := (hPre.broad x).1
    have hg : ‖s.g x x‖ ≤ C + A := by
      have hpow : AndersonAC.S45.power t AndersonAC.S45.beta ≤ 1 := by
        exact Real.rpow_le_one ht.le ht1
          (by norm_num [AndersonAC.S45.beta, AndersonAC.S45.delta])
      have hAterm := mul_le_mul_of_nonneg_left hpow hApos.le
      calc
        ‖s.g x x‖ = ‖s.r x + s.rawLag x‖ := by
          congr 1
          simp [AndersonAC.S45.State.rawLag]
        _ ≤ ‖s.r x‖ + ‖s.rawLag x‖ := norm_add_le _ _
        _ ≤ C + A * AndersonAC.S45.power t AndersonAC.S45.beta :=
          add_le_add hr hraw
        _ ≤ C + A := by linarith
    have hstate : ‖s.g x x‖ + ‖s.r x‖ ≤ C₁ := by
      dsimp [C₁]
      linarith
    let law₁ : AndersonAC.S45.MomentLaw μ t C₁ ξ := {
      measurable := hLaw.measurable
      mean := hLaw.mean
      variance := hLaw.variance
      bounded := hLaw.bounded.mono fun ω hω =>
        hω.trans (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg t))
    }
    have hGm := hGamma P Ω μ t s x ξ ht httG hstate law₁
    have hmean := hGm.2.1
    have hz : ‖s.z t x‖ ≤ Real.sqrt t *
        (A * AndersonAC.S45.power t AndersonAC.S45.beta) := by
      change ‖(Real.sqrt t : ℂ) * s.rawLag x‖ ≤ _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg t)]
      exact mul_le_mul_of_nonneg_left hraw (Real.sqrt_nonneg t)
    have hpowOrder : AndersonAC.S45.beta ≤ 1 / 2 := by
      norm_num [AndersonAC.S45.beta, AndersonAC.S45.delta]
    have hsqrtLe : Real.sqrt t ≤ AndersonAC.S45.power t AndersonAC.S45.beta := by
      dsimp [AndersonAC.S45.power]
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hpowOrder
    have htLe : t ≤ Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta := by
      calc
        t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht.le).symm
        _ = Real.sqrt t * Real.sqrt t := by ring
        _ ≤ Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta :=
          mul_le_mul_of_nonneg_left hsqrtLe (Real.sqrt_nonneg t)
    calc
      ‖(∫ ω, AndersonAC.S45.gamma t s x (ξ ω) ∂μ)‖ =
          ‖((∫ ω, AndersonAC.S45.gamma t s x (ξ ω) ∂μ) + s.z t x) - s.z t x‖ := by
            congr 1
            abel
      _ ≤ ‖(∫ ω, AndersonAC.S45.gamma t s x (ξ ω) ∂μ) + s.z t x‖ +
          ‖s.z t x‖ := norm_sub_le _ _
      _ ≤ G * t + Real.sqrt t *
          (A * AndersonAC.S45.power t AndersonAC.S45.beta) := add_le_add hmean hz
      _ ≤ (G + A) * Real.sqrt t * AndersonAC.S45.power t AndersonAC.S45.beta := by
          have hGterm := mul_le_mul_of_nonneg_left htLe hGpos.le
          nlinarith [hGterm]

/-- Arbitrary finite index types reduce to the canonical finite type for the
conditional deterministic square-stack result. -/
theorem fourth_bounds_square_stack_of_analyticPrestate
    (hAnalytic : analyticPrestateHypothesis) :
    ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
      ∀ (P Ω : Type) [Fintype P] [DecidableEq P] [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : AndersonAC.S45.State P)
        (Λplus Wstar : AndersonAC.S45.Form P) (S cols : Finset P)
        (ξ : P → Ω → ℝ),
        t < t0 → AndersonAC.S45.Prestate t C Λplus Wstar s →
        (∀ x ∈ S, AndersonAC.S45.MomentLaw μ t C (ξ x)) →
        (∀ z : P → ℝ, (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) → ∀ i,
          (∑ x ∈ S,
            |AndersonAC.S45.fourthProxy t s cols i x (z x)| ^ 2) ≤
            C' * AndersonAC.S45.power t AndersonAC.S45.kappa *
              AndersonAC.S45.rowCap t ^ 2) := by
  intro C hC
  obtain ⟨C', hC'pos, t0, ht0, hFin⟩ :=
    fourth_bounds_stack_fin_of_analyticPrestate hAnalytic C hC
  refine ⟨C', hC'pos, t0, ht0, ?_⟩
  intro P Ω instFintype instDecidable mΩ μ instProb t s Λplus Wstar S cols ξ
    htt hPre hLaw z hz i
  let n : ℕ := Fintype.card P
  let e : Fin n ≃ P := (Fintype.equivFin P).symm
  let sFin : AndersonAC.S45.State (Fin n) := State.reindex e s
  let ΛFin : AndersonAC.S45.Form (Fin n) := formReindex e Λplus
  let WFin : AndersonAC.S45.Form (Fin n) := formReindex e Wstar
  let SFin : Finset (Fin n) := S.image e.symm
  let colsFin : Finset (Fin n) := cols.image e.symm
  let ξFin : Fin n → Ω → ℝ := fun j => ξ (e j)
  let zFin : Fin n → ℝ := fun j => z (e j)
  have hPreFin : AndersonAC.S45.Prestate t C ΛFin WFin sFin := by
    simpa [sFin, ΛFin, WFin] using prestate_reindex e t C Λplus Wstar s hPre
  have hLawFin : ∀ j ∈ SFin, AndersonAC.S45.MomentLaw μ t C (ξFin j) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨x, hx, hxe⟩
    subst j
    simpa [ξFin] using hLaw x hx
  have hzFin : ∀ j ∈ SFin, |zFin j| ≤ C * Real.sqrt t := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨x, hx, hxe⟩
    subst j
    simpa [zFin] using hz x hx
  have hFinBound :=
    hFin n Ω μ t sFin ΛFin WFin SFin colsFin ξFin htt hPreFin hLawFin zFin hzFin (e.symm i)
  have hsum :
      (∑ x ∈ S,
        |AndersonAC.S45.fourthProxy t s cols i x (z x)| ^ 2) =
      ∑ j ∈ SFin,
        |AndersonAC.S45.fourthProxy t sFin colsFin (e.symm i) j (zFin j)| ^ 2 := by
    calc
      _ = ∑ x ∈ S,
          |AndersonAC.S45.fourthProxy t sFin colsFin (e.symm i)
            (e.symm x) (zFin (e.symm x))| ^ 2 := by
              apply Finset.sum_congr rfl
              intro x hx
              have hp := fourthProxy_reindex e s t cols i x (z x)
              simpa [sFin, colsFin, zFin] using
                congrArg (fun a : ℝ => a ^ 2) hp.symm
      _ = ∑ j ∈ SFin,
          |AndersonAC.S45.fourthProxy t sFin colsFin (e.symm i) j (zFin j)| ^ 2 := by
              dsimp [SFin]
              rw [Finset.sum_image e.symm.injective.injOn]
  calc
    (∑ x ∈ S,
      |AndersonAC.S45.fourthProxy t s cols i x (z x)| ^ 2) =
        ∑ j ∈ SFin,
          |AndersonAC.S45.fourthProxy t sFin colsFin (e.symm i) j (zFin j)| ^ 2 := hsum
    _ ≤ C' * AndersonAC.S45.power t AndersonAC.S45.kappa *
          AndersonAC.S45.rowCap t ^ 2 := hFinBound

/-- The checked analytic-prestate endpoint extends from `Fin n` to every
finite index type by the state equivalence already used for the proxy stack. -/
theorem analyticPrestate_any :
    ∀ (C : ℝ), 1 ≤ C → ∃ A > 0, ∃ t0 > 0,
      ∀ (P : Type) [Fintype P] [DecidableEq P] (t : ℝ)
        (s : AndersonAC.S45.State P) (Λplus Wstar : AndersonAC.S45.Form P),
        t < t0 → AndersonAC.S45.Prestate t C Λplus Wstar s →
        (∀ i, ‖s.rawLag i‖ ≤ A * AndersonAC.S45.power t AndersonAC.S45.beta ∧
          |s.q i - s.p i| ≤ A * AndersonAC.S45.power t AndersonAC.S45.beta ∧
          (∑ j, s.F t i j) ≤ A ∧ ‖s.h t i i‖ ≤ A * Real.sqrt t) ∧
        (∀ i, ‖diagonal (s.h t i) * s.h t‖ ^ 2 ≤
          A * AndersonAC.S45.power t (AndersonAC.S45.delta / 2)) ∧
        (∀ i, (s.F t ^ 3) i i ≤
          A * AndersonAC.S45.power t AndersonAC.S45.kappa *
            AndersonAC.S45.rowCap t) := by
  intro C hC
  obtain ⟨A, hApos, t0, ht0, hFin⟩ :=
    AndersonAC.AgentS45.analytic_prestate_proof C hC
  refine ⟨A, hApos, t0, ht0, ?_⟩
  intro P instFintype instDecidable t s Λplus Wstar htt hPre
  let n : ℕ := Fintype.card P
  let e : Fin n ≃ P := (Fintype.equivFin P).symm
  let sFin : AndersonAC.S45.State (Fin n) := State.reindex e s
  let ΛFin : AndersonAC.S45.Form (Fin n) := formReindex e Λplus
  let WFin : AndersonAC.S45.Form (Fin n) := formReindex e Wstar
  have hPreFin : AndersonAC.S45.Prestate t C ΛFin WFin sFin := by
    simpa [sFin, ΛFin, WFin] using prestate_reindex e t C Λplus Wstar s hPre
  have hfacts := hFin n t sFin ΛFin WFin htt hPreFin
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi := hfacts.1 (e.symm i)
    have hFfin : sFin.F t = (s.F t).submatrix e e := by
      simpa [sFin] using State.reindex_F e s t
    have hrowsum : (∑ j : Fin n, sFin.F t (e.symm i) j) =
        ∑ j : P, s.F t i j := by
      rw [hFfin]
      exact Fintype.sum_equiv e _ _ (fun j => by simp [Matrix.submatrix_apply])
    rcases hi with ⟨hraw, hqp, hrow, hdiag⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [sFin, State.reindex, AndersonAC.S45.State.rawLag] using hraw
    · simpa [sFin, State.reindex, AndersonAC.S45.State.q,
        AndersonAC.S45.State.p] using hqp
    · rw [← hrowsum]
      exact hrow
    · simpa [sFin, State.reindex_h] using hdiag
  · intro i
    have hi := hfacts.2.1 (e.symm i)
    have hmat : diagonal ((State.reindex e s).h t (e.symm i)) *
        (State.reindex e s).h t =
        (diagonal (s.h t i) * s.h t).submatrix e e := by
      simpa using State.reindex_diagonal_h e s t (e.symm i)
    rw [hmat] at hi
    rw [norm_submatrix_equiv e] at hi
    simpa [sFin] using hi
  · intro i
    have hi := hfacts.2.2 (e.symm i)
    have hpow : (sFin.F t) ^ 3 = (s.F t ^ 3).submatrix e e := by
      let φ := Matrix.reindexRingEquiv ℝ e.symm
      have hbase : φ (s.F t) = sFin.F t := by
        change (s.F t).submatrix e e = (State.reindex e s).F t
        exact (State.reindex_F e s t).symm
      calc
        (sFin.F t) ^ 3 = (φ (s.F t)) ^ 3 := by rw [hbase]
        _ = φ ((s.F t) ^ 3) := (map_pow φ (s.F t) 3).symm
        _ = (s.F t ^ 3).submatrix e e := by
          change (s.F t ^ 3).submatrix e e = _
          rfl
    rw [hpow] at hi
    simpa [sFin, Matrix.submatrix_apply] using hi


open AndersonAC.S45

def AnalyticRows {P : Type} [Fintype P] [DecidableEq P]
    (s : State P) (t A : ℝ) : Prop :=
  (∀ i, ‖s.rawLag i‖ ≤ A * power t AndersonAC.S45.beta ∧
     |s.q i - s.p i| ≤ A * power t AndersonAC.S45.beta ∧
     (∑ j, s.F t i j) ≤ A ∧ ‖s.h t i i‖ ≤ A * Real.sqrt t) ∧
  (∀ i, ‖diagonal (s.h t i) * s.h t‖ ^ 2 ≤ A * power t (delta / 2)) ∧
  (∀ i, (s.F t ^ 3) i i ≤ A * power t kappa * rowCap t)

end AndersonAC.AgentS45
