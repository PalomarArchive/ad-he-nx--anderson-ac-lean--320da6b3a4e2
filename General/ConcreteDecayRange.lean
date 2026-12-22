module

public import AndersonAC.AgentS78Geo.Damped
public import AndersonAC.S6RidgeAlg.Proof
public import AndersonAC.AgentS6.Location

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Range localization and inspection locality on arbitrary finite
index types. Adapted from Yao Xu, S6/Range and AgentS6/TrialLocation
(Apache-2.0). The geometric argument is pointwise and does not impose
a constant-times-square-root bound on the new potential. -/
noncomputable section
namespace Anderson.Scheduling.CT
open AndersonAC AndersonAC.S6 AndersonAC.AgentS78Geo AndersonAC.SolS6
open scoped Matrix Matrix.Norms.L2Operator

section Range
variable {B R : Type} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
variable {d : ℕ} {t c K : ℝ} {r : R → ℂ} {ρ : R → ℝ} {H : Matrix R R ℂ} {C : Matrix R B ℂ}

/-- Damping applied to w − Ew bounds the change in w under conjugation. -/
theorem weighted_source (ht : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c)
    (hr : ∀ i, c ≤ (r i).im) (hgeo : ExteriorGeometry d ρ H C t r)
    (w : EuclideanSpace ℂ R) (hsrc : ∀ i, 0 < ρ i → (Matrix.toEuclideanLin H w) i = 0) :
    ‖Matrix.toEuclideanLin (exponentialWeight (localizationRate d c) t ρ) w‖ ≤ 2 * ‖w‖ := by
  let a := localizationRate d c
  let E := exponentialWeight a t ρ
  let E' := exponentialWeight (-a) t ρ
  let Err := E * H * E' - H
  let y := Matrix.toEuclideanLin E w
  have hsource : Matrix.toEuclideanLin E (Matrix.toEuclideanLin H w) = Matrix.toEuclideanLin H w := by
    ext i
    change ((exponentialWeight a t ρ) *ᵥ (fun j => (Matrix.toEuclideanLin H w) j)) i = _
    simp only [exponentialWeight, Matrix.mulVec_diagonal]
    by_cases hi : 0 < ρ i
    · rw [hsrc i hi]; simp
    · have hz : ρ i = 0 := le_antisymm (le_of_not_gt hi) (hgeo.radius_nonneg i)
      simp [hz]
  have hcomm : (H + Err) * E = E * H := by
    have he : E' * E = 1 := (exponential_weight_inverse a t ρ).2
    rw [show H + Err = E * H * E' by simp [Err], Matrix.mul_assoc,he,Matrix.mul_one]
  have hmul : Matrix.toEuclideanLin (H + Err) y = Matrix.toEuclideanLin H w := by
    have h := congrArg (fun A => Matrix.toEuclideanLin A w) hcomm
    simpa only [y, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply] using h.trans (by
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
          LinearMap.comp_apply] using hsource)
  have heq : Matrix.toEuclideanLin H (w-y) = Matrix.toEuclideanLin Err y := by
    rw [map_add,LinearMap.add_apply] at hmul
    rw [map_sub,← hmul,add_sub_cancel_left]
  obtain ⟨J,T,hJ,hT,hH,hentry,hdegree,hJρ,hTρ⟩ := hgeo.decomposition
  obtain ⟨ha,hrate⟩ := localization_rate_bound d c hc
  have hU := hrate t ht.le ht1
  have hct : 0 ≤ c * t / 4 := by positivity
  have hb : ‖Matrix.toEuclideanLin Err y‖ ≤ c * t / 4 * ‖y‖ := by
    obtain ⟨hrows,hcols⟩ := weighted_error_row_column_bounds d a t ρ J T r ha.le ht.le
      hJ hentry hdegree hJρ hTρ
    have hrow : ∀ i, ∑ j, ‖Err i j‖ ≤ c * t / 4 := by
      intro i
      unfold Err
      rw [hH]
      exact (hrows i).trans hU
    have hcol : ∀ j, ∑ i, ‖Err i j‖ ≤ c * t / 4 := by
      intro j
      unfold Err
      rw [hH]
      exact (hcols j).trans hU
    have h := schur_vec Err _ _ hct hct hrow hcol y
    rwa [Real.sqrt_mul_self hct] at h
  have hlo := damped_lower (J+T) (hJ.add hT) t c ht.le r hr (w-y)
  rw [← hH,heq] at hlo
  have hy : ‖y‖ ≤ ‖w‖ + ‖w-y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le w (w-y)
  change ‖y‖ ≤ 2 * ‖w‖
  apply le_of_mul_le_mul_left _ (mul_pos ht hc)
  nlinarith only [hlo,hb,mul_le_mul_of_nonneg_left hy (mul_pos ht hc).le,
    mul_nonneg (mul_pos ht hc).le (norm_nonneg y)]

theorem exterior_projection (ht : 0 < t) (ht1 : t ≤ 1)
    (hb : BroadBounds c K r) (hK : c ≤ K) (hgeo : ExteriorGeometry d ρ H C t r) (i : R) :
    projectionWeight C i ≤ (2 * Real.sqrt (K / c))^2 *
      Real.exp (-2 * localizationRate d c * t * ρ i) := by
  let a := localizationRate d c
  let L := 2 * Real.sqrt (K / c)
  let p := imagDamping r
  let D := sqrtDamping p
  have hc := hb.1
  have hp : ∀ i, c ≤ p i := fun i => (hb.2 i).2.1
  have hpupper : ∀ i, p i ≤ K := fun i => (hb.2 i).2.2
  have hDunit : IsUnit D.det := sqrtDamping_unit p (fun i => hc.trans_le (hp i))
  refine projection_decay_of_weighted_range C a t L ρ
    (by unfold L; positivity) ?_ i
  intro v hv
  let w := Matrix.toEuclideanLin D⁻¹ v
  have hvw : v = Matrix.toEuclideanLin D w := by
    change v = Matrix.toEuclideanLin D (Matrix.toEuclideanLin D⁻¹ v)
    have h := congrArg (fun A => Matrix.toEuclideanLin A v) (Matrix.mul_nonsing_inv D hDunit)
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      Matrix.toLpLin_one, LinearMap.comp_apply, LinearMap.id_apply] using h.symm
  have hsrc : ∀ j, 0 < ρ j → (Matrix.toEuclideanLin H w) j = 0 := by
    intro j hj
    have h := hgeo.exterior_source v hv j hj
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h
  exact damping_weight_transfer a t c K p ρ v w hc hK hp hpupper hvw
    (weighted_source ht ht1 hc hp hgeo w hsrc)

end Range

def pivotScale (d : ℕ) (c K : ℝ) :=
  min (1/64 : ℝ) (2 * (localizationRate d c / 1024) / (2 * Real.sqrt (K/c))^2)

theorem pivotScale_pos (d : ℕ) {c K : ℝ} (hc : 0 < c) (hK : c ≤ K) :
    0 < pivotScale d c K := by
  have h := hc.trans_le hK
  have ha := (localization_rate_bound d c hc).1
  unfold pivotScale
  positivity

private theorem metric_to_core {ι : Type} [Fintype ι] (dist D : ι → ι → ℝ) (core : Finset ι)
    (s : ℝ) (hs : 0 ≤ s) (h : ∀ i j, dist i j / 2 - s ≤ D i j) (i : ι) :
    distanceToCore dist core i / 2 - s ≤ distanceToCore D core i := by
  unfold distanceToCore
  split_ifs with hc
  · refine Finset.le_inf' hc _ fun b hb => ?_
    have := Finset.inf'_le (dist i) hb
    linarith [h i b]
  · linarith

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  [MeasurableSpace ι]
  {core : Finset ι} {d : ℕ} {c K t ell : ℝ} {r : Ω → ι → ℂ}
  {g0 : Ω → Matrix ι ι ℂ} {order : ι ≃ Fin (Fintype.card ι)}

/-- Locality of the next pivot uses no distributional hypothesis on the
revealed values. In particular it applies when the allowance grows like
a power of the logarithm times the square root of the scale. -/
theorem pivot_near (q : StoppedTrial (Ω := Ω) core t r g0 order)
    (dist D : ι → ι → ℝ) (ht : 0 < t) (hs : t < pivotScale d c K)
    (hell : (1 / 256) * t ^ (-4 : ℤ) ≤ ell)
    (k : ℕ) (ω : Ω) (hk : k < q.stop ω)
    (hb : BroadBounds c K (r ω))
    (hmetric : ∀ i j, dist i j / 2 - t ^ (-(103 / 100 : ℝ)) ≤ D i j)
    (hgeo : ∃ H, ExteriorGeometry d (fun i => max (distanceToCore D core i - 1) 0)
      H (trialCross t (r ω) (q.state k ω)) t (r ω)) :
    distanceToCore dist core (q.pivot k ω) < ell / 2 := by
  obtain ⟨H,hgeo⟩ := hgeo
  let a := localizationRate d c
  let L := 2 * Real.sqrt (K/c)
  let C := trialCross t (r ω) (q.state k ω)
  let m := trialWeights t (r ω) (q.state k ω) (q.ridge k ω)
  have hc := hb.1
  have hK : c ≤ K := (hb.2 (q.pivot k ω)).2.1.trans (hb.2 (q.pivot k ω)).2.2
  have ht1 : t ≤ 1 := (hs.trans_le (min_le_left _ _)).le.trans (by norm_num)
  have ha : 0 < a := (localization_rate_bound d c hc).1
  have hL : 0 < L^2 := by have := hc.trans_le hK; unfold L; positivity
  have hdist := metric_to_core dist D core _ (Real.rpow_nonneg ht.le _) hmetric
  have hm : ∀ i, m i ≤ L ^ 2 * Real.exp (-2 * a * t *
      max (distanceToCore dist core i / 2 - t ^ (-(103 / 100 : ℝ)) - 1) 0) := by
    intro i
    have h₁ : m i ≤ projectionWeight C i :=
      ((ridgeAlgebra_proof _ _ C _ (q.running_ridge k ω hk)).2.2.2.2.1 i).2
    refine (h₁.trans (exterior_projection ht ht1 hb hK hgeo i)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (localization_rate_bound d c hc).1.le) ht.le)
    exact max_le_max (by linarith [hdist i]) le_rfl
  have hx : 2 * leverageScale t ≤ m (q.pivot k ω) := by
    unfold m
    rw [q.pivot_max k ω hk]
    exact (q.running_cap k ω hk).1
  exact pivot_location_at ha hL ht hs m (distanceToCore dist core) ell hell hm _ hx

end Anderson.Scheduling.CT
