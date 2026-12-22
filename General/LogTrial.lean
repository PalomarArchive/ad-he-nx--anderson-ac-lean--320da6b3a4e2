module

public import AndersonAC.S45.ConcentrationPackageProof
public import General.LogLoss

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Local concentration with a scale-dependent prefactor. Adapted from
Yao Xu, S45/OneTrialProof, Apache 2.0. We spend one power of t^eta on
the variable prefactor, keeping three powers in the exponential and
one more degree in the dimension bound. -/
noncomputable section
namespace Anderson.LogLoss
open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators ComplexOrder
open AndersonAC AndersonAC.S45 AndersonAC.AgentS45

theorem cubic_tail (C ε : ℝ) (M : ℕ) (hε : 0 < ε) :
    ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z →
      2 * C * z ^ M * Real.exp (-(ε * z ^ 3)) ≤ Real.exp (-z) := by
  have h1 : ∀ᶠ z in atTop, 2 * C * (z ^ M * Real.exp (-z)) ≤ 1 := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).const_mul (2 * C)
    rw [mul_zero] at ht
    exact ht.eventually (ge_mem_nhds one_pos)
  have h2 : ∀ᶠ z in atTop, 2 / ε ≤ z ^ 2 :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).eventually_ge_atTop _
  have h3 : ∀ᶠ z in atTop, (0 : ℝ) ≤ z := eventually_ge_atTop 0
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨Z, fun z hz => ?_⟩
  obtain ⟨hz1, hz2, hz3⟩ := hZ z hz
  have hkey : z - ε * z ^ 3 ≤ -z := by
    have : 2 ≤ ε * z ^ 2 := by
      have := mul_le_mul_of_nonneg_left hz2 hε.le
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
    nlinarith [mul_le_mul_of_nonneg_right this hz3]
  have hpos : 0 ≤ z ^ M := pow_nonneg hz3 M
  have hC : 0 ≤ 2 * C * z ^ M ∨ 2 * C * z ^ M < 0 := le_or_gt 0 _
  rcases hC with hC | hC
  · calc 2 * C * z ^ M * Real.exp (-(ε * z ^ 3))
        = 2 * C * z ^ M * Real.exp (z - ε * z ^ 3) * Real.exp (-z) := by
          rw [mul_assoc _ (Real.exp _), ← Real.exp_add]; ring_nf
      _ ≤ 2 * C * z ^ M * Real.exp (-z) * Real.exp (-z) := by
          gcongr
      _ ≤ 1 * Real.exp (-z) := by
          gcongr
          calc 2 * C * z ^ M * Real.exp (-z) = 2 * C * (z ^ M * Real.exp (-z)) := by ring
            _ ≤ 1 := hz1
      _ = Real.exp (-z) := one_mul _
  · have : 2 * C * z ^ M * Real.exp (-(ε * z ^ 3)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC.le (Real.exp_pos _).le
    exact this.trans (Real.exp_pos _).le

theorem variable_trial (d : ℕ) :
    ∃ t₀ > 0, ∀ (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (s : ℕ) (t C : ℝ) (a : TrialInputs μ ℱ s d t C) (failure : Set Ω),
    0 < t → t < t₀ → 1 ≤ C → 6 * C * Aconst ^ 3 * power t eta ≤ 1 →
    failure ⊆ a.crossing →
    μ failure ≤ ENNReal.ofReal (Real.exp (-power t (-eta))) := by
  obtain ⟨cc, hcc, hconc⟩ := matrix_concentration_proof goldenThompson_S45
  set M : ℕ := 1200000 * d with hMdef
  obtain ⟨Z,hZ⟩ := cubic_tail 1 cc (M+1) hcc
  set m := max Z 1 with hmdef
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm0 : 0 < m := by linarith
  set y0 := 1 / m with hy0def
  have hy0pos : 0 < y0 := by positivity
  have hy01 : y0 ≤ 1 := by rw [hy0def, div_le_one hm0]; exact hm1
  set t0 := y0 ^ (1 / eta) with ht0def
  have ht0pos : 0 < t0 := Real.rpow_pos_of_pos hy0pos _
  have ht01 : t0 ≤ 1 := Real.rpow_le_one hy0pos.le hy01 (by have := eta_pos; positivity)
  refine ⟨t0, ht0pos, ?_⟩
  intro Ω _ μ _ ℱ s t C a failure ht htt0 hC hsmall hfail
  have ht1 : t ≤ 1 := (htt0.trans_le ht01).le
  set y := power t eta with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos ht _
  have hyy0 : y < y0 := by
    have h := Real.rpow_lt_rpow ht.le htt0 eta_pos
    have e : t0 ^ eta = y0 := by
      rw [ht0def, one_div, Real.rpow_inv_rpow hy0pos.le (ne_of_gt eta_pos)]
    rw [e] at h
    exact h

  have hy1 : y ≤ 1 := hyy0.le.trans hy01
  set z := 1 / y with hzdef
  have hzZ : Z ≤ z := by
    refine (le_max_left Z 1).trans ?_
    rw [hzdef, le_div_iff₀ hy0]
    have := mul_lt_mul_of_pos_left hyy0 hm0
    rw [hy0def, mul_one_div_cancel (ne_of_gt hm0)] at this
    exact this.le
  have hc0 : 0 < C := one_pos.trans_le hC
  have ha := one_le_Aconst
  have ha3 : 1 ≤ Aconst ^ 3 := one_le_pow₀ ha
  have hcy : C * y ≤ 1 := by
    refine le_trans ?_ hsmall
    exact mul_le_mul_of_nonneg_right (by nlinarith) hy0.le
  have hCZ : C ≤ z := (le_div_iff₀ hy0).mpr hcy
  have hz0 : 0 < z := hc0.trans_le hCZ
  have hratio : z ^ 3 ≤ 1 / (4 * C * Aconst ^ 3 * y ^ 4) := by
    have hbase : 4 * C * Aconst ^ 3 * y ≤ 1 := by
      change 6 * C * Aconst ^ 3 * y ≤ 1 at hsmall
      exact le_trans (by gcongr; norm_num) hsmall
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 4 * C * Aconst ^ 3 * y := by rw [hzdef]; field_simp
      _ ≤ _ := hbase
  -- per-monitor events
  set b : Fin s → ℝ := fun i => monitorBudget t (a.kind i) with hbdef
  set E : Fin s → Set Ω := fun i =>
    {ω | ∃ N : ℕ, b i / 2 < ‖partialSum (centered μ ℱ (a.raw i)) N ω‖} with hEdef
  set B : Fin s → Set Ω := fun i => ⋃ N : ℕ,
    {ω | ¬ ‖∑ k ∈ Finset.range N, μ[a.raw i (k + 1) | ℱ k] ω‖ ≤
      C * monitorBias t (a.kind i)} with hBdef
  have hB0 : ∀ i, μ (B i) = 0 := by
    intro i
    refine measure_iUnion_null fun N => ?_
    have h := a.drift i N
    rw [ae_iff] at h
    exact h
  set Et : ℝ := Real.exp (-(cc * z ^ 3)) with hEtdef
  have hEi : ∀ i, μ (E i) ≤ ENNReal.ofReal (2 * (a.dimension i : ℝ) * Et) := by
    intro i
    obtain ⟨hbpos, hJpos, hVpos, hmin, -⟩ := monitor_facts hC ht ht1 (a.kind i)
    have h := hconc (Fin (a.dimension i)) Ω μ ℱ (centered μ ℱ (a.raw i)) (a.envelope i)
      (C * monitorJump t (a.kind i)) (C * monitorVariance t (a.kind i)) (b i / 2)
      hJpos hVpos (by simp only [hbdef]; positivity) (a.differences i)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Fintype.card_fin]
    have hexp : Real.exp (-cc * min ((b i / 2) ^ 2 / (C * monitorVariance t (a.kind i)))
        (b i / 2 / (C * monitorJump t (a.kind i)))) ≤ Et := by
      rw [hEtdef]
      apply Real.exp_le_exp.2

      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hratio.trans hmin) hcc.le)
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  -- the crossing is inside the union
  have hsub : failure ⊆ (⋃ i, E i) ∪ ⋃ i, B i := by
    intro ω hω
    obtain ⟨i, N, hiN⟩ := hfail hω
    by_cases hB : ω ∈ B i
    · exact Or.inr (Set.mem_iUnion.2 ⟨i, hB⟩)
    · left
      refine Set.mem_iUnion.2 ⟨i, N, ?_⟩
      have hdrift : ‖∑ k ∈ Finset.range N, μ[a.raw i (k + 1) | ℱ k] ω‖ ≤
          C * monitorBias t (a.kind i) := by
        by_contra hc
        exact hB (Set.mem_iUnion.2 ⟨N, hc⟩)
      have hbias := (monitor_facts hC ht ht1 (a.kind i)).2.2.2.2 hsmall
      have hsplit := partialSum_centered (μ := μ) (ℱ := ℱ) (a.raw i) N ω
      have htri := norm_add_le (partialSum (centered μ ℱ (a.raw i)) N ω)
        (∑ k ∈ Finset.range N, μ[a.raw i (k + 1) | ℱ k] ω)
      rw [← hsplit] at htri
      show b i / 2 < _
      simp only [hbdef] at hiN ⊢
      linarith
  have hfin : μ failure ≤ ∑ i, μ (E i) := by
    calc μ failure ≤ μ ((⋃ i, E i) ∪ ⋃ i, B i) := measure_mono hsub
      _ ≤ μ (⋃ i, E i) + μ (⋃ i, B i) := measure_union_le _ _
      _ = μ (⋃ i, E i) := by rw [measure_iUnion_null hB0, add_zero]
      _ ≤ ∑ i, μ (E i) := measure_iUnion_fintype_le μ E
  -- final numeric bound
  have hdim : (∑ i, (a.dimension i : ℝ)) ≤ C * z ^ M := by
    have h := a.dimensions
    have e : power t (-6 * (d : ℝ)) = z ^ M := by
      have e1 : -6 * (d : ℝ) = eta * (-(M : ℝ)) := by
        rw [hMdef]; push_cast; norm_num [eta]; ring
      simp only [power_def]
      rw [e1, Real.rpow_mul ht.le, Real.rpow_neg (Real.rpow_nonneg ht.le _), Real.rpow_natCast,
        hzdef, hydef, power_def, one_div, inv_pow]
    rw [e] at h
    exact h
  have hnum : 2 * (∑ i, (a.dimension i : ℝ)) * Et ≤ Real.exp (-power t (-eta)) := by
    have hpz : power t (-eta) = z := by
      simp only [power_def]; rw [Real.rpow_neg ht.le, hzdef, hydef, power_def, one_div]
    rw [hpz]
    calc 2 * (∑ i, (a.dimension i : ℝ)) * Et ≤ 2 * (C * z ^ M) * Et := by
          gcongr

      _ ≤ 2 * 1 * z ^ (M+1) * Real.exp (-(cc * z ^ 3)) := by
        rw [hEtdef, pow_succ z M]
        calc
          _ ≤ 2 * (z * z ^ M) * Real.exp (-(cc * z ^ 3)) := by gcongr
          _ = _ := by ring
      _ ≤ Real.exp (-z) := hZ z hzZ
  calc μ failure ≤ ∑ i, μ (E i) := hfin
    _ ≤ ∑ i, ENNReal.ofReal (2 * (a.dimension i : ℝ) * Et) := Finset.sum_le_sum fun i _ => hEi i
    _ = ENNReal.ofReal (∑ i, 2 * (a.dimension i : ℝ) * Et) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        positivity
    _ = ENNReal.ofReal (2 * (∑ i, (a.dimension i : ℝ)) * Et) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-power t (-eta))) := ENNReal.ofReal_le_ofReal hnum

end Anderson.LogLoss
