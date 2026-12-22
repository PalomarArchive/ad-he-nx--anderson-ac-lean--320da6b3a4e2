module

public import General.ConcreteComparisonPrepare

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The estimates for the ordinary and last sweeps depend on the split
only through the scalar input bound. In particular, changing the law while
keeping that bound fixed does not change the admissible starting scales. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Sweep OAI.Anderson AndersonAC Filter
open scoped Matrix.Norms.L2Operator

variable {P P' : Law} {d m : ℕ} {S g H K C A cP CP cL CL C₀ E t₀ M c B q : ℝ}
  {W : Split P (rarity d)} {W' : Split P' (rarity d)}

/-- Both occurrences of the law in the numerical tests are through the
same real scalar. The current matrix and the trial values are arbitrary. -/
theorem Tests.changeLaw (h : Tests W cP CP cL CL C₀ C K H S t₀)
    (he : W'.inputConstant = W.inputConstant) :
    Tests W' cP CP cL CL C₀ C K H S t₀ := by
  refine ⟨h.constants,h.one,h.budget,?_,h.covers,?_⟩
  · rw [he]
    exact h.guards
  · intro m j g E p old r ξ hm hg hs hj hj' hi t t' ht hp hb hξ
    rw [he] at hξ
    exact h.install p old r ξ hm hg hs hj hj' hi ht hp hb hξ

/-- Choose the cutoff in the induction before selecting the split. -/
theorem Tests.finish_uniform (base : Tests W' (cP/2) (2*CP) (cL/2) (2*CL) C₀ C K H S t₀)
    (hpos : 0 < t₀) (hd : 3 ≤ d) (hcP : 0 < cP) (hCP : cP ≤ CP) (hcL : 0 < cL) (hCL : 0 < CL)
    (hC₀ : 4/cP^2+1 ≤ C₀) (hM : 1 ≤ M) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ N : ℕ, ∃ t > 0, ∀ {P : Law} (W : Split P (rarity d)), W.inputConstant = W'.inputConstant →
    ∀ {g : ℝ} {m : ℕ} {E q : ℝ}
      (T : ∀ i : Block d m g, PreScore i S) (U : Anchors d m g),
    0 < g → g ≤ 1/2 → d ≤ startDepth g → N ≤ startDepth g → 4*startDepth g ≤ m →
    initial g m < t → ChargeBound d m C →
    (∀ᵐ ω ∂W.random (ranks capacity) (Torus d m), Seed E g cP CP cL CL C₀ (firstState T ω)) →
    BranchGoal W T U E (cP/2) (2*CP) (cL/2) (2*CL) C₀ H q
      (Clearing W T U E (cP/2) (2*CP) (cL/2) (2*CL) C₀ C M c B) →
    ∃ (J : Journal d m) (R : Record d m),
      mixed W J g S q ∧ LocalResidual W T U J R E C H := by
  obtain ⟨N,v,hv,hfin⟩ := final_position d hd hcP hCP hcL hCL hC₀ hM hc hB
  refine ⟨N,min t₀ v,lt_min hpos hv,?_⟩
  intro P W he g m E q T U hg hs hk hn hm ht hf hseed hgoal
  have h := base.changeLaw he
  obtain ⟨J,R,hj,hfinal,hcomm,hclear⟩ := hgoal
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  have hs₁ : g ≤ 1 := by linarith
  have hp := h.prepare (by omega) hg hs₁ hk hm ht₁ hf hseed hcomm hclear
  have hposition := hfin W T U J R E hg hs₁ hn hm ht₂ hp
  have hlast : 2*height g m < t₀ := by
    have hh := Metric.level_le_start hg (show startDepth g ≤ m by omega) m
    rw [show 2*height g m = level g m m by
      rw [level,← height_eq (show startDepth g ≤ m by omega),two_mul]]
    exact hh.trans_lt ht₁
  have htest := finalTests_of_commit (by omega) hg hs hk hm h.constants h.guards hlast hf hfinal
  exact ⟨J,R,hj,local_of_final W T U J R h.constants.p h.constants.inv hposition htest⟩

/-- The size of the terminal tile budget can be fixed for every split
with a given input bound. -/
theorem uniform_residual (d : ℕ) {D : ℝ} (hD : 1 ≤ D) {C : ℝ} (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∀ {P : Law} (W : Split P (rarity d)), W.inputConstant = D →
    ∀ g : ℝ, ∀ᶠ m : ℕ in atTop,
    ∀ {K : ℝ} (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
      (J : Journal d m) (R : Record d m) (E : ℝ),
    LocalResidual W T U J R E C H → Residual W T U J R E C := by
  obtain ⟨B,hB,hpass⟩ := SplitSweep.success_physical d hC hD
  refine ⟨B,hB,?_⟩
  intro H hH P W heq g
  obtain ⟨t,ht,hs⟩ := hpass H hH
  filter_upwards [residual_small g ht,eventually_ge_atTop (1:ℕ)] with m hsmall hm
  intro K T U J R E hloc
  filter_upwards [hloc] with ω hw
  intro hp hok
  obtain ⟨r,hentry,hchecked⟩ := hw hp hok
  refine ⟨r,hentry.toEntry,?_⟩
  intro D he h h₀ hξ
  rw [heq] at hξ
  exact hs D hm h hsmall h₀ (hentry.startRows he) hξ
    (SplitSweep.split_hops W ω g E _ r (residualInput W g ω) (2*height g m) (1/2))
    hentry.metric hchecked

theorem uniform_diagonal (d : ℕ) {D : ℝ} (hD : 1 ≤ D) {C : ℝ} (hC : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∀ {P : Law} (W : Split P (rarity d)), W.inputConstant = D →
    ∀ g : ℝ, 0 < g → g ≤ 1/2 → ∀ᶠ m : ℕ in atTop,
    ∀ {K : ℝ} (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
      (J : Journal d m) (R : Record d m) (E : ℝ),
    2 ≤ d → d ≤ startDepth g → 4*startDepth g ≤ m →
    LocalResidual W T U J R E C H → endControl W T U J R E (residualBounds hC) := by
  obtain ⟨B,hB,hres⟩ := uniform_residual d hD hC
  refine ⟨B,hB,?_⟩
  intro H hH P W heq g hg hs
  filter_upwards [hres H hH W heq g,diagonal_of_residual W hC g hg hs] with m hr hd
  intro K T U J R E hd' hk hm hloc
  exact hd T U J R E hd' hk hm (hr T U J R E hloc)

end Anderson.Scheduling.Schedule.Replay
