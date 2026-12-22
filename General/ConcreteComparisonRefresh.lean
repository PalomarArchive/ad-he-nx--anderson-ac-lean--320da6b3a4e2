module

public import General.ConcreteComparisonAmbient

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Uniform reset on physical endpoints, including sharp inverse-form
and kernel estimates suitable for iteration through all the scales. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open AndersonAC AgentS78 S78 Matrix
open scoped Matrix.Norms.L2Operator

variable {d m : ℕ} {t A B C : ℝ} {s : Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem frozen_norm (h : IsDampedEndpoint s r t) :
    matrixNorm (squareKernel ((Real.sqrt t : ℂ) • resetInverse (S45.restrict s.M s.active)
      (fun i => r i.val) t)) = Kn s t := by
  rw [Kn, normalizedInverse, frozen_inverse h, padM_squareKernel, norm_eq, norm_eq, norm_padM]

theorem repaired_of_reset (h : Frozen A t s r) (ht : Small A C t)
    (hA : 0 < A) (hB : 0 < B) (hC : B ≤ C) {ζ : s.active → ℂ}
    (hζ : ‖ζ‖ ≤ t ^ (0.35 * S78.delta))
    (ho : ResetOutput (S45.restrict s.M s.active) (fun i => r i.val) ζ t B)
    (hd : ∀ i, (1 / A) / 2 ≤ (((fun i : s.active => r i.val) + ζ) i).im) :
    Repaired C t s r (recovered s r ζ t) (r + padV s.active ζ) := by
  let next := recovered s r ζ t
  have hp : ∀ i ∈ s.active, 0 ≤ (r i).im := fun i hi =>
    (one_div_pos.mpr hA).le.trans (h.broad i hi).2
  have he : B * ‖ζ‖ ≤ C * t ^ (0.35 * S78.delta) :=
    mul_le_mul hC hζ (norm_nonneg _) (hB.le.trans hC)
  have he' : C * t ^ (0.35 * S78.delta) < 1 := ht.variation.trans_lt (by norm_num)
  have hsmall := he.trans_lt he'
  have hr : B * t ^ (0.10 * S78.delta) ≤ 1 / 20 :=
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.positive.le _)).trans ht.rows
  obtain ⟨hfix,hk,hinv⟩ := reset_step s.active (S45.restrict s.M s.active) r ζ t B s next
    rfl rfl (frozen_inverse h.damped) rfl ho hp hB.le hsmall h.kernel
  refine ⟨rfl,rfl,recovered_damped h.damped ht.positive (by positivity) hd,hfix,
    recovered_rows h hB ht.positive hζ hr ho, recovered_kernel h hA ho hsmall,?_,
    hk.trans (add_le_add_right he _),?_⟩
  · rw [add_sub_cancel_left]
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg ht.positive.le _)).mpr fun i => ?_
    unfold padV
    split
    · exact (norm_le_pi_norm _ _).trans hζ
    · rw [norm_zero]
      exact Real.rpow_nonneg ht.positive.le _
  · intro y hy
    have h₀ : 0 ≤ B * ‖ζ‖ := mul_nonneg hB.le (norm_nonneg _)
    have hnn := Xof_nonneg s r t y
    obtain ⟨l,u⟩ := hinv y hy
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith)) hnn).trans l,
      u.trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith)) hnn)⟩

set_option maxHeartbeats 1300000 in
theorem refresh {A : ℝ} (hA : 1 ≤ A) :
    ∃ B ≥ (1 : ℝ), ∀ C ≥ B, ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ →
    ∀ {d m : ℕ}, ResetFor d m A C t := by
  have hp := zero_lt_one.trans_le hA
  obtain ⟨B,u,hB,hu,H⟩ := SolS78.diagonal_reset_of_variation
    Blueprint.Packages.ward SolS78.reset_variation_proof (1 / A) (8 * A)
      (one_div_pos.mpr hp) (by linarith)
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro C hC
  obtain ⟨v,hv,hs⟩ := small A C
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro t ht hsmall d m s r h
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp hsmall
  have hh := hs t ht ht₂
  let M := S45.restrict s.M s.active
  let a := fun i : s.active => r i.val
  let : Nonempty s.active := h.nonempty.to_subtype
  have hm : ∀ i j, M i j = M j i ∧ (M i j).im = 0 := fun i j => h.damped.1 i.val j.val
  have ha (i : s.active) : 1/A ≤ (a i).im ∧ (a i).im ≤ 8*A ∧ ‖a i‖ ≤ 8*A := by
    have hb : ‖a i‖ ≤ 8*A := (h.broad i.val i.property).1.trans (by linarith)
    exact ⟨(h.broad i.val i.property).2,(Complex.im_le_norm _).trans hb,hb⟩
  have he : S45.restrict s.g s.active = resetInverse M a t := frozen_block h.damped
  have hl (i : s.active) : ‖resetInverse M a t i i - a i‖ ≤ t ^ (0.36 * S78.delta) := by
    rw [← he]
    exact h.lag i.val i.property
  have hg (i : s.active) : (resetInverse M a t i i).im ≤ 8*A := by
    refine (Complex.im_le_norm _).trans ((norm_le_norm_sub_add _ (a i)).trans ?_)
    have hb : ‖a i‖ ≤ A := (h.broad i.val i.property).1
    exact (add_le_add ((hl i).trans hh.norm) hb).trans (by linarith)
  have hK : matrixNorm (squareKernel ((Real.sqrt t : ℂ) • resetInverse M a t)) < 1 / 2 :=
    (frozen_norm h.damped).trans_lt h.norm
  have hr (v : s.active → ℂ) :
      ‖(1 - squareKernel ((Real.sqrt t : ℂ) • resetInverse M a t))⁻¹ *ᵥ v‖ ≤
        8 * A * Real.log (1 / t) * ‖v‖ := by
    rw [← he]
    exact row_operator hA hh h.resolvent v
  obtain ⟨ζ,hζ,ho,hd⟩ := H s.active M a t ht ht₁ hm ha hg hK hr
    ((pi_norm_le_iff_of_nonneg (Real.rpow_nonneg ht.le _)).mpr hl)
  exact ⟨_,_,repaired_of_reset h hh hp hB ((le_max_right _ _).trans hC)
    hζ ho (fun i => (hd i).1)⟩

end Anderson.Scheduling.Recenter
