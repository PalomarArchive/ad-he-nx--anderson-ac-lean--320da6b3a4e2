module

public import General.TransferForms

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu, LocalTransferProof and LocalTransferLProof,
   Apache 2.0. This variant works on arbitrary finite index types and
   concludes the four ambient estimates, with no reserve requirement. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve
open Matrix AndersonAC.S45
open scoped Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 1000000 in
theorem all_transfers :
    ∀ (d : ℕ) (C c : ℝ), 1 ≤ C → 0 < c →
    ∃ t0 > 0, ∀ (U V : Type) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] (t b θ : ℝ)
    (dist : U → U → ℝ) (r : U → ℂ) (res : Finset (U))
    (cover : TileCover (P := U) (I := V) d t b C dist)
    (q : Sequence (U)) (blocks : Fin cover.count → Finset ℕ) (D0 : RMat (U)),
    0 < t → t < t0 → 0 < b → b ≤ t → 1 / 4 ≤ θ → θ ≤ 5 / 8 →
    ShellBounds d C dist → q.wellFormed t r → (q.state 0).live = Finset.univ →
    (∀ k < q.length, ∃! T, k ∈ blocks T) → (∀ T, blocks T ⊆ Finset.range q.length) →
    (∀ k < q.length, ∀ x, q.pivot k = some x → ∀ T, k ∈ blocks T → x ∈ cover.tile T) →
    (∀ k l, k < q.length → l < q.length → ∀ x y,
      q.pivot k = some x → q.pivot l = some y → cover.site x = cover.site y → k = l) →
    TraceTails q t C c r res dist →
    (∀ k < q.length, (q.stepL t r k).IsSymm ∧ q.stepL t r k *ᵥ (fun _ => 1) = 0) →
    formComparable (qform D0) (spatialEnergy cover.site b cover.energy) C →
    (∀ i, (q.state 0).ambientLag t r i = 0) →
    (∀ i, ((q.state 0).ambient r).fourthRow t Finset.univ i ≤ 3 / 4 * rowCap t) →
    (∀ i ∈ res, ((q.state 0).ambient r).fourthRow t res i ≤ θ^2 * rowCap t) →
    (∀ T, localBudget cover T (q.Jrecord t r (blocks T)) (q.Lrecord t r (blocks T))
      (q.lagRecord t r (blocks T)) (q.rowRecord t r Finset.univ (blocks T))
      (q.rowRecord t r res (blocks T))) →
    ‖q.Jrecord t r (Finset.range q.length)‖ ≤ power t (delta / 10) ∧
    formAbsLe (qform (q.Lrecord t r (Finset.range q.length))) (qform D0) (power t (delta / 10)) ∧
    (∀ i, ‖q.lagRecord t r (Finset.range q.length) i‖ ≤ power t S45.beta) ∧
    (∀ i, q.rowRecord t r Finset.univ (Finset.range q.length) i ≤ 1 / 4) := by
  have hL := localTransferL_proof
  intro d C c hC hc
  have hC0 : 0 < C := by linarith
  obtain ⟨CL, hCL, tL, htL, hLmain⟩ := hL d C c hC hc
  obtain ⟨t1, ht1, htail⟩ := tail_small C C c d hc
  set C' : ℝ := max (C + 1) CL with hC'def
  have hC'pos : 0 < C' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hC1 : C + 1 ≤ C' := le_max_left _ _
  have hCLle : CL ≤ C' := le_max_right _ _
  obtain ⟨t2, ht2, hs2⟩ := power_small (e := delta / 40) (by norm_num [delta]) (a := 1 / C')
    (by positivity)
  obtain ⟨t3, ht3, hs3⟩ := power_small (e := delta / 2000) (by norm_num [delta])
    (a := 1 / (4 * C')) (by positivity)
  obtain ⟨t4, ht4, hs4⟩ := power_small (e := delta / 50) (by norm_num [delta]) (a := 1 / C')
    (by positivity)
  obtain ⟨t5, ht5, hs5⟩ := power_small (e := 3) (by norm_num) (a := 2 / c) (by positivity)
  refine ⟨min (min (min tL t1) (min t2 t3)) (min (min t4 t5) 1),
    by positivity, ?_⟩
  intro U V _ _ _ _ t b θ dist r res cover q blocks D0 ht htt hb hbt hθ1 hθ2 hshell hwf hlive0 hblk hbsub
    htile hdistinct htails hstepL hcomp hu0 hrow0 hres0 hbud
  have httL : t < tL := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
    (min_le_left _ _)))
  have htt1 : t < t1 := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
    (min_le_right _ _)))
  have htt2 : t < t2 := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
    (min_le_left _ _)))
  have htt3 : t < t3 := lt_of_lt_of_le htt (le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
    (min_le_right _ _)))
  have htt4 : t < t4 := lt_of_lt_of_le htt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
    (min_le_left _ _)))
  have htt5 : t < t5 := lt_of_lt_of_le htt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
    (min_le_right _ _)))
  have ht1' : t ≤ 1 := (lt_of_lt_of_le htt (le_trans (min_le_right _ _) (min_le_right _ _))).le
  -- the L part
  have hLpart := hLmain U V t b θ dist r res cover q blocks D0 ht httL hb hbt hθ1 hθ2 hshell hwf
    hlive0 hblk hbsub htile hdistinct htails hstepL hcomp hu0 hrow0 hres0 hbud
  -- kernel parameters
  set u : ℝ := c * t ^ 3 / 2 with hudef
  have hu0' : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    have h := hs5 t ht htt5
    have : power t 3 = t ^ 3 := by
      show t ^ (3 : ℝ) = t ^ 3; exact_mod_cast Real.rpow_natCast t 3
    rw [this] at h
    rw [hudef]
    have := mul_lt_mul_of_pos_left h hc
    rw [mul_div_cancel₀ _ (ne_of_gt hc)] at this
    linarith
  set A : ℝ := power t (-C) with hAdef
  have hA0 : 0 ≤ A := (Real.rpow_pos_of_pos ht _).le
  set R : ℝ := power t (-6) with hRdef
  set S : ℝ := C * power u (-(d : ℝ)) with hSdef
  have hS1' : 1 ≤ power u (-(d : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0' hu1 (by simp)
  have hS0 : 0 ≤ S := by positivity
  have hSge : 1 ≤ S := by nlinarith
  have hcount1 : ∀ x, (∑ j, Real.exp (-u * dist j x)) ≤ S := by
    intro x
    have := hshell.count u hu0' hu1 x
    calc (∑ j, Real.exp (-u * dist j x)) = ∑ j, Real.exp (-u * dist x j) :=
          Finset.sum_congr rfl fun j _ => by rw [hshell.symmetric]
      _ ≤ S := this
  have hcount2 : ∀ i, (∑ x, Real.exp (-u * dist i x)) ≤ S := fun i => hshell.count u hu0' hu1 i
  have htailt : A * Real.exp (-u * R) * S ^ 2 ≤ t := htail t ht htt1
  have hTAIL : ∀ e, e ≤ 1 → A * Real.exp (-u * R) * S ^ 2 ≤ power t e := fun e he =>
    htailt.trans (le_power_of_le_one ht ht1' he)
  have hTAIL1 : ∀ i, A * Real.exp (-u * R) * ∑ x, Real.exp (-u * dist i x) ≤
      A * Real.exp (-u * R) * S ^ 2 := by
    intro i
    refine mul_le_mul_of_nonneg_left ((hcount2 i).trans ?_) (by positivity)
    nlinarith
  -- pivots, overlap, buffer
  have hinj : ∀ k l, k < q.length → l < q.length → ∀ x, q.pivot k = some x →
      q.pivot l = some x → k = l :=
    fun k l hk hl x hx hy => hdistinct k l hk hl x x hx hy rfl
  have hov : ∀ i, ((Finset.univ.filter fun T => i ∈ cover.inner T).card : ℝ) ≤ C :=
    fun i => cover.overlap i
  have hbuf : ∀ T, ∀ x ∈ cover.tile T, ∀ i, i ∉ cover.inner T → R ≤ dist i x := cover.buffer
  have hexpu : ∀ z : ℝ, Real.exp (-c * t ^ 3 * z) = Real.exp (-(2 * u) * z) := fun z => by
    rw [hudef]; ring_nf
  -- J
  have hJ : ‖q.Jrecord t r (Finset.range q.length)‖ ≤ (C + 1) * power t (delta / 8) := by
    have h := matrix_transfer q.length q.pivot hinj blocks hblk hbsub cover.inner cover.tile dist
      hshell.nonneg C (power t (delta / 8)) A u R S hu0'.le hA0
      (Real.rpow_pos_of_pos ht _).le hC0.le hS0 hov htile hbuf hcount1 hcount2
      (fun k => q.stepJ t r k) (fun k hk hpv => (step_none hwf hk hpv).1)
      (fun k hk x hpv i j => by rw [← hexpu]; exact htails.J k hk x hpv i j)
      (fun T => (hbud T).2.2.1)
    have h2 := hTAIL (delta / 8) (by norm_num [delta])
    calc ‖q.Jrecord t r (Finset.range q.length)‖ ≤ C * power t (delta / 8) +
          A * Real.exp (-u * R) * S ^ 2 := h
      _ ≤ (C + 1) * power t (delta / 8) := by linarith
  -- lag
  have hlag : ∀ i, ‖q.lagRecord t r (Finset.range q.length) i‖ ≤
      (C + 1) * power t (11 * delta / 25) := by
    intro i
    have h := scalar_transfer q.length q.pivot hinj blocks hblk hbsub cover.inner cover.tile dist
      C (power t (11 * delta / 25)) A u R hu0'.le hA0 (Real.rpow_pos_of_pos ht _).le hov htile hbuf
      (fun k => q.stepLag t r k) (fun k hk hpv => (step_none hwf hk hpv).2.1)
      (fun k hk x hpv i => by rw [← hexpu]; exact htails.lag k hk x hpv i)
      (fun T i hi => by
        have := (hbud T).1 i hi
        simpa [Sequence.lagRecord, Finset.sum_apply] using this) i
    have h2 := (hTAIL1 i).trans (hTAIL (11 * delta / 25) (by norm_num [delta]))
    have e : q.lagRecord t r (Finset.range q.length) i =
        ∑ k ∈ Finset.range q.length, q.stepLag t r k i := by
      simp [Sequence.lagRecord, Finset.sum_apply]
    rw [e]; linarith
  -- rows
  have hrowb : ∀ (cols : Finset (U)), (cols = Finset.univ ∨ cols = res) → ∀ i,
      |q.rowRecord t r cols (Finset.range q.length) i| ≤ (C + 1) * power t (delta / 2000) := by
    intro cols hcols i
    have h := scalar_transfer q.length q.pivot hinj blocks hblk hbsub cover.inner cover.tile dist
      C (power t (delta / 2000)) A u R hu0'.le hA0 (Real.rpow_pos_of_pos ht _).le hov htile hbuf
      (fun k => q.stepRow t r cols k) (fun k hk hpv => (step_none hwf hk hpv).2.2 cols)
      (fun k hk x hpv i => by
        rw [← hexpu]
        have h3 := htails.rows k hk x hpv i
        rcases hcols with rfl | rfl
        · rw [Real.norm_eq_abs]; linarith [abs_nonneg (q.stepRow t r res k i)]
        · rw [Real.norm_eq_abs]; linarith [abs_nonneg (q.stepRow t r Finset.univ k i)])
      (fun T i hi => by
        have := (hbud T).2.1 i hi
        rw [Real.norm_eq_abs]
        rcases hcols with rfl | rfl
        · simpa [Sequence.rowRecord, Finset.sum_apply] using this.1
        · simpa [Sequence.rowRecord, Finset.sum_apply] using this.2) i
    have h2 := (hTAIL1 i).trans (hTAIL (delta / 2000) (by norm_num [delta]))
    have e : q.rowRecord t r cols (Finset.range q.length) i =
        ∑ k ∈ Finset.range q.length, q.stepRow t r cols k i := by
      simp [Sequence.rowRecord, Finset.sum_apply]
    rw [e, ← Real.norm_eq_abs]; linarith
  -- smallness for validity
  have hp40 : C' * power t (delta / 40) ≤ 1 := by
    have := hs2 t ht htt2
    rw [lt_div_iff₀ hC'pos] at this; linarith
  have hp2000 : C' * power t (delta / 2000) ≤ 1 / 4 := by
    have := hs3 t ht htt3
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hp50 : C' * power t (delta / 50) ≤ 1 := by
    have := hs4 t ht htt4
    rw [lt_div_iff₀ hC'pos] at this; linarith
  have hpw : ∀ e, 0 ≤ power t e := fun e => (Real.rpow_pos_of_pos ht _).le
  have hrc : 0 ≤ rowCap t := hpw _
  have e8 : power t (delta / 8) = power t (delta / 40) * power t (delta / 10) := by
    rw [← power_split ht]; norm_num [delta]
  have e44 : power t (11 * delta / 25) = power t (delta / 50) * power t S45.beta := by
    rw [← power_split ht]; norm_num [delta, S45.beta]
  -- formAbsLe monotonicity
  have hLmono : ∀ a', CL * power t (delta / 8) ≤ a' →
      formAbsLe (qform (q.Lrecord t r (Finset.range q.length))) (qform D0) a' := by
    intro a' ha' f
    have h := hLpart f
    have hpos : 0 < CL * power t (delta / 8) := by
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos ht (delta / 8))
    have hR0 : 0 ≤ qform D0 f := by
      by_contra hneg
      push Not at hneg
      have : CL * power t (delta / 8) * qform D0 f < 0 := mul_neg_of_pos_of_neg hpos hneg
      linarith [abs_nonneg (qform (q.Lrecord t r (Finset.range q.length)) f)]
    exact h.trans (mul_le_mul_of_nonneg_right ha' hR0)
  refine ⟨?_,?_,?_,?_⟩
  · -- J validity
    refine hJ.trans ?_
    rw [e8]
    have : (C + 1) * power t (delta / 40) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hC1 (hpw _)) hp40
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (hpw _) this
  · refine hLmono _ ?_
    rw [e8]
    have : CL * power t (delta / 40) ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hCLle (hpw _)) hp40
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (hpw _) this
  · intro i
    refine (hlag i).trans ?_
    rw [e44]
    have : (C + 1) * power t (delta / 50) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hC1 (hpw _)) hp50
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (hpw _) this
  · intro i
    have hrr' : q.rowRecord t r Finset.univ (Finset.range q.length) i ≤ (C + 1) * power t (delta / 2000) :=
      (le_abs_self _).trans (hrowb Finset.univ (Or.inl rfl) i)
    have hc1 : (C + 1) * power t (delta / 2000) ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_right hC1 (hpw _)) hp2000
    exact hrr'.trans hc1

end AndersonAC.AgentS45.NoReserve
