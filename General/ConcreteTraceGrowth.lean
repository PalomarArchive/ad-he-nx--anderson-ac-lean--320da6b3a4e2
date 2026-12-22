module

public import General.PolynomialLoss

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The logarithmic posterior diameter can be handled in the same trace
bounds as a uniformly bounded scalar. The constants for the inverse depend
only on the stage data. In particular they stay fixed as the scale tends
to zero. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve.Trace
open Anderson.LogLoss Filter Topology S45 Set

/-- Convert an eventual estimate to the scale cutoff used in the deletion lemmas. -/
theorem below_cut {P : ℝ → Prop} (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, P t) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → P t := by
  obtain ⟨u,hu,hs⟩ := Metric.mem_nhdsWithin_iff.mp hp
  refine ⟨u,hu,?_⟩
  intro t ht hs'
  exact hs ⟨by rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos ht]; exact hs',ht⟩

theorem inverse_limits (B : ℝ) (hB : 0 < B) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ →
      let L := logFactor t^2
      let G := 12 * B * L
      1 ≤ L ∧ Real.sqrt t < (4 * (3 * B * L)^2)⁻¹ ∧
      (2 * G + G^2) * (2 * B^2) * power t (1/4) ≤ 1 / 8 ∧
      L * power t (1/4) ≤ 1 ∧ L * power t (delta / 2) ≤ power t beta := by
  apply below_cut
  let G₀ := 12 * B
  have hG₀ : 0 ≤ G₀ := by dsimp [G₀]; positivity
  filter_upwards [bound_eventually,small_sqrt (3 * B),
    (absorb ((2 * G₀ + G₀^2) * (2 * B^2)) 4 (show (0:ℝ) < 1 / 4 by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num)),
    (absorb 1 2 (show (0:ℝ) < 1 / 4 by norm_num)).eventually (gt_mem_nhds zero_lt_one),
    spend 1 2 (show beta < delta / 2 by norm_num [beta,delta]),self_mem_nhdsWithin]
    with t hl hs hk he hd ht
  change 0 < t at ht
  let L := logFactor t^2
  have hL : 1 ≤ L := one_le_pow₀ hl.1
  have hL' := zero_lt_one.trans_le hL
  refine ⟨hL,?_,?_,?_,?_⟩
  · rw [← one_div,lt_div_iff₀ (by change 0 < 4 * (3 * B * L)^2; positivity)]
    exact hs
  · have hG := Growth.scalar hL hG₀
    have hh := ((((Growth.fixed L (show (0:ℝ) ≤ 2 by norm_num)).times hG hL).plus
      (hG.power 2) hL).times (Growth.fixed L (show 0 ≤ 2 * B^2 by positivity)) hL).bound
    change (2 * (G₀*L) + (G₀*L)^2) * (2*B^2) ≤ (2*G₀ + G₀^2) * (2*B^2) * L^2 at hh
    have hL2 : L^2 = logFactor t^4 := by dsimp [L]; ring
    rw [hL2] at hh
    exact (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ht.le _)).trans (le_of_lt hk)
  · change (1:ℝ) * logFactor t^2 * t ^ ((1:ℝ)/4) < 1 at he
    rw [one_mul] at he
    exact he.le
  · rw [one_mul] at hd
    exact hd

theorem poly_cut {n : ℕ} {A : ℝ} (_hA : 0 ≤ A) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ X, Growth (logFactor t^2) n X A → t ≤ 1 / (1 + X) := by
  filter_upwards [bound_eventually,self_mem_nhdsWithin,
    (absorb (1+A) (2*n) (show (0:ℝ) < 1 by norm_num)).eventually
      (gt_mem_nhds zero_lt_one)] with t hl ht h
  change 0 < t at ht
  intro X hx
  have hX := hx.left
  have hL : 1 ≤ logFactor t^2 := one_le_pow₀ hl.1
  have hh := ((Growth.fixed (logFactor t^2) zero_le_one).plus hx hL).bound
  rw [max_eq_right (Nat.zero_le n),← pow_mul] at hh
  change (1+A) * logFactor t ^ (2*n) * t ^ (1:ℝ) < 1 at h
  rw [Real.rpow_one] at h
  exact (le_div_iff₀' (by positivity)).mpr
    ((mul_le_mul_of_nonneg_right hh ht.le).trans h.le)

theorem trace_limits (G₀ B F R : ℝ) (hg : 0 ≤ G₀) (hb : 0 ≤ B)
    (hf : 0 ≤ F) (hr : 0 ≤ R) :
    ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ →
      let G := G₀ * logFactor t^2
      t ≤ 1 / (1 + (2*G + G^2 + 4) * B^2) ∧
      t ≤ 1 / (1 + B^2 * (2*G + G^2 + 2*B) * B^2) ∧
      t ≤ 1 / (1 + 2 * (4 * (1+G)^3 * G * B^3 * F)) ∧
      t ≤ 1 / (1 + R * ((G + 4*B)*B + (2*G + G^2 + 4)*B^3*F) * (B*F)) := by
  apply below_cut
  filter_upwards [bound_eventually,
    poly_cut (n := 2) (show 0 ≤ (2*G₀ + G₀^2 + 4) * B^2 by positivity),
    poly_cut (n := 2) (show 0 ≤ B^2 * (2*G₀ + G₀^2 + 2*B) * B^2 by positivity),
    poly_cut (n := 4) (show 0 ≤ 2 * (4 * (1+G₀)^3 * G₀ * B^3 * F) by positivity),
    poly_cut (n := 2)
      (show 0 ≤ R * ((G₀ + 4*B)*B + (2*G₀ + G₀^2 + 4)*B^3*F) * (B*F) by positivity)]
      with t hl hJ hL hrow hlag
  let u := logFactor t ^ 2
  have hu : 1 ≤ u := one_le_pow₀ hl.1
  have h₁ := Growth.fixed u zero_le_one
  have h₂ := Growth.fixed u (show (0:ℝ) ≤ 2 by norm_num)
  have h₄ := Growth.fixed u (show (0:ℝ) ≤ 4 by norm_num)
  have hG := Growth.scalar hu hg
  have hB := Growth.fixed u hb
  have hF := Growth.fixed u hf
  have hR := Growth.fixed u hr
  have hz := ((h₂.times hG hu).plus (hG.power 2) hu)
  have hJ' := hz.plus h₄ hu
  refine ⟨hJ _ (hJ'.times (hB.power 2) hu),hL _ ?_,hrow _ ?_,hlag _ ?_⟩
  · exact ((hB.power 2).times (hz.plus (h₂.times hB hu) hu) hu).times (hB.power 2) hu
  · exact h₂.times ((((h₄.times ((h₁.plus hG hu).power 3) hu).times hG hu).times
      (hB.power 3) hu).times hF hu) hu
  · have hleft := (hG.plus (h₄.times hB hu) hu).times hB hu
    have hright := (hJ'.times (hB.power 3) hu).times hF hu
    exact (hR.times (hleft.plus hright hu) hu).times (hB.times hF hu) hu

end AndersonAC.AgentS45.NoReserve.Trace
