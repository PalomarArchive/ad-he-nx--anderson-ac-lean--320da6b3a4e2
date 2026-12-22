module

public import General.Restore

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
A uniform choice of the pruning parameter. We use compactness of the
coefficient sphere. A nonzero quadratic has a small sublevel set in the
common support interval. The density bound and the loss estimate leave
a fixed amount of the retained mass outside that set.
-/

noncomputable section
namespace Anderson.Moments
open Pruning MeasureTheory Set Filter Topology Matrix
open scoped ENNReal

open Polynomial in
private theorem quad_null {v : V} (hv : v ≠ 0) : volume {x | quad v x = 0} = 0 := by
  let p : Polynomial ℝ := C (v 0) + C (v 1) * X + C (v 2) * X^2
  have he (x : ℝ) : p.eval x = quad v x := by simp [p, expand]
  have hp : p ≠ 0 := by
    intro hp
    apply hv
    have hall (x : ℝ) : v 0 + v 1*x + v 2*x^2 = 0 := by
      rw [← expand, ← he, hp, eval_zero]
    have h0 := hall 0
    have h1 := hall 1
    have hm := hall (-1)
    funext i
    fin_cases i <;> norm_num at h0 h1 hm ⊢ <;> linarith
  exact measure_mono_null (fun x hx => (he x).trans hx)
    ((finite_setOfPred_isRoot hp).measure_zero volume)

private theorem small_sublevel (R B : ℝ) {v : V} (hv : v ≠ 0) :
    ∃ (ε : ℝ) (S : Set ℝ), 0 < ε ∧ MeasurableSet S ∧
      (∀ x, |x| ≤ R → x ∉ S → ε < |quad v x|) ∧
      ∀ P : Law, P.B ≤ B → P.μ.real S ≤ 1/4 := by
  let S : ℕ → Set ℝ := fun n => Icc (-R) R ∩ {x | |quad v x| ≤ rate n}
  have hm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_Icc.inter (measurableSet_le (quad_cont v).abs.measurable measurable_const)
  have hfin (n : ℕ) : volume (S n) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt isCompact_Icc.measure_lt_top).ne
  have hmono : Antitone S := by
    intro i j hij x hx
    refine ⟨hx.1, (show |quad v x| ≤ rate j from hx.2).trans ?_⟩
    unfold rate
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hlim := tendsto_measure_iInter_atTop
    (μ := (volume : Measure ℝ)) (fun n => (hm n).nullMeasurableSet) hmono ⟨0,hfin 0⟩
  have hr : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : volume (⋂ n, S n) = 0 := by
    refine measure_mono_null ?_ (quad_null hv)
    intro x hx
    exact abs_nonpos_iff.mp (ge_of_tendsto' hr fun n => (mem_iInter.mp hx n).2)
  rw [hzero] at hlim
  have hlt : Tendsto (fun n => B * volume.real (S n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero, mul_zero] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_mul B
  obtain ⟨n,hn⟩ := (hlt.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 4 by norm_num))).exists
  refine ⟨rate n,S n,rate_pos n,hm n,?_,?_⟩
  · intro x hx hs
    exact lt_of_not_ge (fun h => hs ⟨abs_le.mp hx,h⟩)
  intro P hP
  have hp := P.density (S n)
  rw [Measure.smul_apply, smul_eq_mul] at hp
  have hd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin n)) hp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal P.Bpos.le] at hd
  exact hd.trans ((mul_le_mul_of_nonneg_right hP (ENNReal.toReal_nonneg)).trans hn.le)

private theorem surviving_square (P : Law) (n : ℕ) (v : V) :
    v ⬝ᵥ (gram (surviving P n) *ᵥ v) = ∫ x in kept P n, quad v x ^ 2 ∂P.μ := by
  simp only [dotProduct, surviving, gram_mul, ← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    conv_rhs => rw [sq]; lhs; unfold quad
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact (P.continuous_int (continuous_const.mul ((feature_cont i).mul (quad_cont v)))).restrict

private theorem sphere_lower (R B δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Law) (n : ℕ) (v : V), P.R ≤ R → P.B ≤ B →
      P.μ.real (kept P n)ᶜ ≤ 1/4 → ‖v‖ = δ →
      c ≤ v ⬝ᵥ (gram (surviving P n) *ᵥ v) := by
  by_contra! h
  choose P n v hR hB hl hv hsmall using fun i => h (rate i) (rate_pos i)
  have hVs (i : ℕ) : v i ∈ Metric.sphere (0 : V) δ := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hv i
  obtain ⟨u,hu,φ,hφ,hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hVs
  have hne : u ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hu
    exact norm_pos_iff.mp (hu.symm ▸ hδ)
  obtain ⟨ε,S,hε,hS,haway,hvol⟩ := small_sublevel R B hne
  have henv : Continuous (envelope R) := by unfold envelope; fun_prop
  have hcl : Tendsto (fun i => envelope R (v (φ i)-u)) atTop (𝓝 0) := by
    simpa [Function.comp_def, envelope] using
      henv.continuousAt.tendsto.comp (hlim.sub_const u)
  have hr : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hk,hk'⟩ := ((hcl.eventually (gt_mem_nhds (half_pos hε))).and
    ((hr.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2 * (ε/2)^2 by positivity)))).exists
  let i := φ k
  let A := (S ∪ (kept (P i) (n i))ᶜ)ᶜ
  have hA : MeasurableSet A := (hS.union (kept_meas _ _).compl).compl
  have hm : 1/2 ≤ (P i).μ.real A := by
    unfold A
    rw [measureReal_compl (hS.union (kept_meas _ _).compl), probReal_univ]
    linarith [measureReal_union_le (μ := (P i).μ) S (kept (P i) (n i))ᶜ, hvol (P i) (hB i), hl i]
  have hlower : (∫ x, A.indicator (fun _ => (ε/2)^2) x ∂(P i).μ) ≤
      ∫ x in kept (P i) (n i), quad (v i) x ^ 2 ∂(P i).μ := by
    rw [← integral_indicator (kept_meas _ _)]
    refine integral_mono_ae ((integrable_const _).indicator hA)
      (((P i).continuous_int ((quad_cont _).pow 2)).indicator (kept_meas _ _)) ?_
    filter_upwards [(P i).support] with x hx
    by_cases ha : x ∈ A
    · have hnot : x ∉ S := fun hs => ha (Or.inl hs)
      have hkeep : x ∈ kept (P i) (n i) := by
        by_contra hno
        exact ha (Or.inr hno)
      rw [indicator_of_mem ha, indicator_of_mem hkeep]
      have hq := quad_bound (hx.trans (hR i)) (v i - u)
      rw [show quad (v i - u) x = quad (v i) x - quad u x by
        simp only [expand, Pi.sub_apply]; ring] at hq
      have hdist : |quad (v i) x - quad u x| < ε/2 := hq.trans_lt hk
      apply sq_le_sq.mpr
      rw [abs_of_pos (half_pos hε)]
      linarith [haway x (hx.trans (hR i)) hnot,
        abs_sub_abs_le_abs_sub (quad u x) (quad (v i) x),
        abs_sub_comm (quad u x) (quad (v i) x)]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [integral_indicator_const _ hA, smul_eq_mul, ← surviving_square] at hlower
  exact (not_le_of_gt (hsmall i)) (hk'.le.trans
    ((mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans hlower))

private theorem dot_raw (P : Law) (A : Set ℝ) (v : V) :
    v ⬝ᵥ raw (P.μ.restrict A) = ∫ x in A, quad v x ∂P.μ := by
  simp only [dotProduct, raw, quad, ← integral_const_mul]
  rw [← integral_finsetSum]
  exact fun i _ => (P.continuous_int (continuous_const.mul (feature_cont i))).restrict

private theorem dot_gap_le (P : Law) (n : ℕ) (v : V) {t : ℝ} (ht : 0 < t)
    (ht' : t < 1) (hv : ∀ x, |x| ≤ P.R → |quad v x| ≤ 1) :
    v ⬝ᵥ gap P t n ≤ P.μ.real (kept P n)ᶜ := by
  have he : v ⬝ᵥ raw P.μ = ∫ x, quad v x ∂P.μ := by
    simpa only [Measure.restrict_univ] using dot_raw P univ v
  rw [gap, dotProduct_smul, dotProduct_sub, he, surviving, dot_raw, smul_eq_mul,
    ← integral_add_compl (kept_meas P n) (P.continuous_int (quad_cont v)), add_sub_cancel_left]
  have hnorm := norm_setIntegral_le_of_norm_le_const_ae
    (f := quad v) (C := 1) (measure_lt_top P.μ (kept P n)ᶜ)
    (ae_restrict_of_ae (P.support.mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact hv x hx))
  rw [Real.norm_eq_abs, one_mul] at hnorm
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hnorm) ht.le).trans
    (mul_le_of_le_one_left measureReal_nonneg ht'.le)

private theorem loss_control (R c : ℝ) (hc : 0 < c) : ∃ n : ℕ, ∀ P : Law, P.R ≤ R →
    P.μ.real (kept P n)ᶜ < min c (1/4) := by
  have hr : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun n => 2 * rate n * (2*(R+1))) atTop (𝓝 0) := by
    simpa using (hr.const_mul 2).mul_const (2*(R+1))
  obtain ⟨n,hn⟩ := (hu.eventually (gt_mem_nhds
    (lt_min hc (show (0:ℝ) < 1 / 4 by norm_num)))).exists
  refine ⟨n,fun P hP => ?_⟩
  rw [measureReal_compl (kept_meas P n), probReal_univ]
  nth_rw 1 [← root_full P]
  refine (core_cost P.μ _ (rate_pos n).le (root P)).trans_lt (lt_of_le_of_lt ?_ hn)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (rate_pos n).le)
  simp only [Cell.width, root]
  linarith

private theorem small_sphere (R t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : V, ‖v‖ ≤ δ → ∀ x : ℝ, |x| ≤ R+1 →
      |quad v x| ≤ min (t/2) (1-t) := by
  have henv : Continuous (envelope (R+1)) := by unfold envelope; fun_prop
  have he : envelope (R+1) 0 < min (t/2) (1-t) := by
    simpa [envelope] using lt_min (half_pos ht) (sub_pos.mpr ht')
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (henv.continuousAt.preimage_mem_nhds (gt_mem_nhds he))
  refine ⟨ε/2, half_pos hε,fun v hv x hx => (quad_bound hx v).trans ?_⟩
  have hmem : v ∈ Metric.ball (0 : V) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hv.trans_lt (half_lt_self hε)
  exact (show envelope (R+1) v < min (t/2) (1-t) from hball hmem).le

/-- If the moment form on a fixed sphere exceeds the linear term in the
correction equation, the matrix is nonsingular and the solution lies in
the ball bounded by that sphere. -/
private theorem correction_small (M : Mat) (y : V) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hM : ∀ v : V, ‖v‖ = δ → c ≤ v ⬝ᵥ (M *ᵥ v)) (hy : ∀ v : V, ‖v‖ = δ → v ⬝ᵥ y < c) :
    IsUnit M.det ∧ ‖M⁻¹ *ᵥ y‖ ≤ δ := by
  have hscale (x : V) (hx : 0 < ‖x‖) : ‖(δ/‖x‖) • x‖ = δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hδ hx),div_mul_cancel₀ _ hx.ne']
  have hu : IsUnit M.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x z he
    by_contra hne
    obtain h := hM _ (hscale (x-z) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, he, sub_self, smul_zero, dotProduct_zero] at h
    exact hc.not_ge h
  refine ⟨hu, ?_⟩
  by_contra! hbig
  let x := M⁻¹ *ᵥ y
  have he : M *ᵥ x = y := by
    rw [show x = M⁻¹ *ᵥ y from rfl, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have hx : 0 < ‖x‖ := hδ.trans hbig
  have hr := hscale x hx
  have h := hM _ hr
  rw [Matrix.mulVec_smul, he, dotProduct_smul, smul_eq_mul] at h
  have hlt : δ / ‖x‖ < 1 := (div_lt_one hx).mpr hbig
  exact (not_lt_of_ge h) ((mul_lt_mul_of_pos_left (hy _ hr) (div_pos hδ hx)).trans
    (mul_lt_of_lt_one_left hc hlt))

/-- The same pruning parameter works for every law in the bounded class.
The bounds on the reweighting hold throughout the retained set. -/
theorem uniform_weight_bounds (R B t : ℝ) (_hR : 0 < R) (_hB : 0 < B)
    (ht : 0 < t) (ht' : t < 1) :
    ∃ n : ℕ, ∀ P : Law, P.R ≤ R → P.B ≤ B → IsUnit (gram (surviving P n)).det ∧
      ∀ x ∈ kept P n, t/2 ≤ t + quad (coefficients P t n) x ∧
        t + quad (coefficients P t n) x ≤ 1 := by
  obtain ⟨δ,hδ,henv⟩ := small_sphere R t ht ht'
  obtain ⟨c,hc,hpos⟩ := sphere_lower R B δ hδ
  obtain ⟨n,hn⟩ := loss_control R c hc
  refine ⟨n,fun P hR hB => ?_⟩
  obtain ⟨hl,hl'⟩ := lt_min_iff.mp (hn P hR)
  have hy : ∀ v : V, ‖v‖ = δ → v ⬝ᵥ gap P t n < c := by
    intro v hv
    refine (dot_gap_le P n v ht ht' ?_).trans_lt hl
    intro x hx
    refine (henv _ hv.le x (by linarith)).trans ?_
    exact (min_le_right _ _).trans (sub_le_self _ ht.le)
  obtain ⟨hu,hsmall⟩ := correction_small (gram (surviving P n)) (gap P t n) hδ hc
    (fun v hv => hpos P n v hR hB hl'.le hv) hy
  refine ⟨hu, fun x hx => ?_⟩
  have hroot := core_sub P.μ (rate n) 0 (root P) hx
  have hbox : |x| ≤ R+1 := by
    have hP : |x| ≤ P.R+1 := abs_le.mpr ⟨hroot.1.le, hroot.2⟩
    linarith
  have hq := henv (coefficients P t n) hsmall x hbox
  obtain ⟨ha,hb⟩ := le_min_iff.mp hq
  exact ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp hb).2]⟩

end Anderson.Moments
