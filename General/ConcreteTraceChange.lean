module

public import General.ConcreteTraceExterior

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Two-sided physical distance decay for each actual clearing. The
column bound is applied to the more distant of the two indices, using
symmetry to absorb both physical distances at the smaller rate. -/
noncomputable section
namespace Anderson.Sweep
open AndersonAC S78 S6 AgentS78Geo Scheduling
variable {d m : ℕ} {E t c C cP P : ℝ} {r : Torus d m → ℂ}
  {p p' : Potential (Torus d m)} {s s' : Endpoint (Torus d m)}

namespace Change

theorem radius_lower (hmetric : SplitSweep.MetricBound s.active t) (hC : 4 ≤ C)
    (ht : 0 < t) (ht1 : t ≤ 1) (s' : Endpoint (Torus d m)) (i : Torus d m) :
    max (distanceTo (physicalDistance d m) (s.active \ s'.active) i - C * t ^ (-1.03 : ℝ)) 0 ≤
      2 * radius s s' i := by
  let O := s.active \ s'.active
  have htau : 1 ≤ t ^ (-1.03:ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
  have hτ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.le (-1.03:ℝ))
  have hr : 0 ≤ radius s s' i := le_max_right _ _
  apply max_le _ (by linarith)
  by_cases ho : O.Nonempty
  · obtain ⟨b,hb,hbeq⟩ := Finset.exists_mem_eq_inf' ho (dist s i)
    have hd : distanceTo (physicalDistance d m) O i ≤ physicalDistance d m i b := by
      apply csInf_le
      · refine ⟨0,?_⟩
        rintro z ⟨y,_,rfl⟩
        unfold physicalDistance
        positivity
      · exact ⟨b,hb,rfl⟩
    have hr' : dist s i b - 1 ≤ radius s s' i := by
      change _ ≤ max (distanceToCore (dist s) O i - 1) 0
      rw [distanceToCore,dif_pos ho,hbeq]
      exact le_max_left _ _
    have hm : physicalDistance d m i b / 2 - t^(-1.03:ℝ) ≤ dist s i b := hmetric i b
    change distanceTo (physicalDistance d m) O i - _ ≤ _
    linarith
  · have hd : distanceTo (physicalDistance d m) O i = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp ho]; simp [distanceTo]
    change distanceTo (physicalDistance d m) O i - _ ≤ _
    rw [hd]; linarith

theorem prefactor (hcP : 0 < cP) (hP : 1 ≤ P)
    (ht : 0 < t) (ht1 : t ≤ 1) (hts : t ≤ (cP/4)^2) :
    Real.sqrt t * (4/(t*cP)) ≤ t ^ (-P) := by
  have hh : Real.sqrt t ≤ cP/4 := (Real.sqrt_le_sqrt hts).trans_eq
    (Real.sqrt_sq (by positivity))
  calc Real.sqrt t * (4/(t*cP)) = (4*Real.sqrt t/cP) * t⁻¹ := by ring
       _ ≤ 1 * t⁻¹ := mul_le_mul_of_nonneg_right ((div_le_one hcP).mpr (by linarith))
          (by positivity)
       _ ≤ t ^ (-P) := by
          rw [one_mul,← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)

theorem one_sided (h : Positioned p E t s r) (h' : Positioned p' E t s' r)
    (hsub : s'.active ⊆ s.active) (heq : FarRows s s') (hm : 0 < m)
    (hcP : 0 < cP) (hr : ∀ i, cP ≤ (r i).im) (hP : 1 ≤ P)
    (ht : 0 < t) (ht1 : t ≤ 1) (hts : t ≤ (cP/4)^2) (i j : Torus d m) :
    ‖survivorDifference s s' t i j‖ ≤
      t ^ (-P) * Real.exp (-(SolS6.localizationRate d cP * t * radius s s' i)) := by
  unfold survivorDifference
  split_ifs with hij
  · rw [normalizedInverse,normalizedInverse,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,← mul_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left
      (weighted h h'.damped hsub heq hm hcP hr ht ht1 i j hij.2) (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (prefactor hcP hP ht ht1 hts) (Real.exp_nonneg _)
  · rw [norm_zero]; positivity

end Change

open Change

theorem Positioned.change_decay (h : Positioned p E t s r) (h' : Positioned p' E t s' r)
    (hsub : p'.live ⊆ p.live)
    (heq : ∀ i ∈ s.active, (∀ o ∈ s.active \ s'.active,
      1 < terminalDistance (nnGraph d m) (Finset.univ \ s.active) i o) →
      ∀ j ∈ s'.active, s.M i j = s'.M i j)
    (hm : 0 < m) (hmetric : SplitSweep.MetricBound s.active t)
    (hcP : 0 < cP) (hr : ∀ i, cP ≤ (r i).im) (hC : 4 ≤ C) (hc : 0 < c)
    (hcr : c ≤ SolS6.localizationRate d cP / 4) (hP : 1 ≤ P)
    (ht : 0 < t) (ht1 : t ≤ 1) (hts : t ≤ (cP/4)^2) (i j : Torus d m) :
    let O := s.active \ s'.active
    ‖survivorDifference s s' t i j‖ ≤ t ^ (-P) * Real.exp (-c * t *
      (max (distanceTo (physicalDistance d m) O i - C * t ^ (-1.03 : ℝ)) 0 +
       max (distanceTo (physicalDistance d m) O j - C * t ^ (-1.03 : ℝ)) 0)) := by
  intro O
  have hsub' : s'.active ⊆ s.active := by rw [h'.active,h.active]; exact hsub
  have hw := one_sided h h' hsub' heq hm hcP hr hP ht ht1 hts
  let x := fun a => max (distanceTo (physicalDistance d m) O a - C * t ^ (-1.03:ℝ)) 0
  have hdec (a) (ha : x i + x j ≤ 4 * radius s s' a) :
      Real.exp (-(SolS6.localizationRate d cP * t * radius s s' a)) ≤
        Real.exp (-c * t * (x i + x j)) := by
    have hr₀ : 0 ≤ radius s s' a := le_max_right _ _
    have ht' : c * (x i + x j) ≤ SolS6.localizationRate d cP * radius s s' a := by
      have hh := mul_le_mul_of_nonneg_left ha hc.le
      linarith [mul_le_mul_of_nonneg_right hcr hr₀]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left ht' ht.le])
  have hi : x i ≤ 2 * radius s s' i := radius_lower hmetric hC ht ht1 s' i
  have hj : x j ≤ 2 * radius s s' j := radius_lower hmetric hC ht ht1 s' j
  rcases le_total (radius s s' j) (radius s s' i) with hle|hle
  · exact (hw i j).trans (mul_le_mul_of_nonneg_left (hdec i (by linarith))
      (Real.rpow_nonneg ht.le _))
  · rw [SolS78.survivor_difference_symmetric s s' r t h.damped h'.damped i j]
    exact (hw j i).trans (mul_le_mul_of_nonneg_left (hdec j (by linarith))
      (Real.rpow_nonneg ht.le _))

end Anderson.Sweep
