module

public import General.SelectedLaw
public import General.RawTrial
public import General.TrialScale

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional numerical failures on retained histories. The stopped
trial and its own internal filtration may depend on the conditioning
event. No estimate is requested on a null history. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Filter Scales LogLoss
open AndersonAC.S45 AndersonAC.S78 AndersonAC.AgentS45
open scoped ENNReal

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem conditioned_to_joint {A F : Set (Experiment α ι)} (hA : MeasurableSet A)
    (hp : 0 < (W.random Q ι).real A) {b : ℝ} (hb : 0 ≤ b)
    (hh : W.conditioned Q A (A ∩ F) ≤ ENNReal.ofReal b) :
    (W.random Q ι).real (A ∩ F) ≤ (W.random Q ι).real A * b := by
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal hb] at he
  change (W.conditioned Q A).real (A ∩ F) ≤ b at he
  rw [conditioned,measureReal_ennreal_smul_apply,measureReal_restrict_apply' hA,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),
    inter_eq_self_of_subset_left inter_subset_left] at he
  exact (inv_mul_le_iff₀ hp).mp he

def RawCover (D k : ℕ) (C t : ℝ) (A F : Set (Experiment α ι)) : Prop :=
  ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Experiment α ι))) (s M : ℕ)
    (a : OrderedRawBounds (W.conditioned Q A) ℱ s M t (C * logFactor t^k)),
    0 < M ∧ (M : ℝ) ≤ C * logFactor t^k * power t (-6 * (D : ℝ)) ∧
    (∑ i, (a.dimension i : ℝ)) ≤ C * logFactor t^k * power t (-6 * (D : ℝ)) ∧
    A ∩ F ⊆ crosses a

theorem raw_cover_bound (D k : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ g₀ > 0, ∀ g, 0 < g → g < g₀ →
    ∀ j m n : ℕ, startDepth g ≤ j → j ≤ m → n ≤ j+1 →
    ∀ c : ℝ, 4*c ≤ eta →
    ∀ (P : Law) (p : ℝ) (W : Split P p) (α : Type) [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q],
    ∀ (ι : Type) [DecidableEq ι] [Fintype ι] (A F : Set (Experiment α ι)),
    MeasurableSet A →
    (0 < (W.random Q ι).real A → W.RawCover Q D k C (level g j m) A F) →
    (W.random Q ι).real (A ∩ F) ≤ (W.random Q ι).real A * birthBound c n := by
  obtain ⟨u,hu,h⟩ := raw_trial D k hC
  refine ⟨min (min (1/2) u) ((4:ℝ)⁻¹ ^ 2),lt_min (lt_min (by norm_num) hu)
    (by norm_num),?_⟩
  intro g hg hs j m n hj hm hn c hc P p W α _ Q _ I _ _ A F ha hcov
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  have hs' : g ≤ 1 := (lt_min_iff.mp h₁).1.le.trans (by norm_num)
  have hj' : 2 ≤ j := (depth_growth 2 hg h₂.le).trans hj
  by_cases hp : 0 < (W.random Q I).real A
  · haveI := W.conditioned_prob Q hp
    obtain ⟨ℱ,s,M,a,hM,hm',hd,hf⟩ := hcov hp
    apply W.conditioned_to_joint Q ha hp (Real.exp_pos _).le
    have hu' := small_levels (j := j) hu hg h₁ (hj.trans hm)
    exact (h _ _ ℱ s M _ a (A ∩ F) (level_pos hg _ _) hu' hM hm' hd hf).trans
      (ENNReal.ofReal_le_ofReal (trial_rate (level_pos hg _ _)
        (level_upper hg hs' hj hm) hj' hn hc))
  · have hz := le_antisymm (not_lt.mp hp) measureReal_nonneg
    rw [hz,zero_mul]
    exact (measureReal_mono inter_subset_left).trans hz.le

end Anderson.Split
