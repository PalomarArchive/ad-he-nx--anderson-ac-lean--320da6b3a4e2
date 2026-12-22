module

public import General.Stopped
public import General.StepWitness

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A stopped local trial on the split field. No estimates on individual
matrix increments or probabilities are required in the input data. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales AndersonAC.S45 AndersonAC.Monitor Set
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

/-- At each active step the monitor has an actual input state with
deterministic prestate and form comparisons. A trial installs either
the full stage variance or just the residual at an early clearing. -/
def PhysicalMonitor (D : ℕ) (C g : ℝ) (j m : ℕ) (A F : Set (Experiment α ι)) : Prop :=
  ∃ (v : ℝ) (T : W.Stopped Q A F g v C j m D),
    (v = level g j m ∨ (2*j ≤ m ∧ v = Scales.residual g (j-startDepth g))) ∧
    ∀ i k, k < T.M → ∀ ω, T.T.run k ω = true →
      Step C (level g j m) (T.kind i) (T.T.remaining k ω) (T.eval i k ω)

theorem physical_monitor_cover {C : ℝ} (hC : 1 ≤ C) :
    ∃ Z : ℝ, C ≤ Z ∧ ∃ g₀ > 0,
    ∀ g, 0 < g → g < g₀ → ∀ j m : ℕ, startDepth g ≤ j → j ≤ m →
    ∀ (α : Type) [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
      (ι : Type) [DecidableEq ι] [Fintype ι] (A F : Set (Experiment α ι)) (D : ℕ),
      MeasurableSet A → 0 < (W.random Q ι).real A →
      W.PhysicalMonitor Q D C g j m A F → W.RawCover Q D 16 Z (level g j m) A F := by
  obtain ⟨Z,hZ,u,hu,hr⟩ := step_rates hC W.inputConstant_ge
  refine ⟨Z,hZ,min (1/2) (min 1 u),lt_min (by norm_num) (lt_min zero_lt_one hu),?_⟩
  intro g hg hs j m hj hm α _ Q _ ι _ _ A F D hA hp hw
  obtain ⟨v,T,hv,hstep⟩ := hw
  have hs' := (lt_min_iff.mp hs).1.le
  have ht := level_pos hg j m
  have htu := lt_min_iff.mp (small_levels (j := j) (lt_min zero_lt_one hu) hg hs (hj.trans hm))
  have hvar : 0 < v ∧ v ≤ level g j m ∧ level g j m - v ≤ 4*(level g j m)^2 := by
    rcases hv with rfl | ⟨he,rfl⟩
    · exact ⟨ht,le_rfl,by rw [sub_self]; positivity⟩
    · exact early_variance hg (by linarith) hj he
  refine T.cover hA hp hg hs' hj hm htu.1 hC hZ ?_
  intro i k hk ω hω
  exact hr ht htu.1.le htu.2 hvar.1.le hvar.2.1 hvar.2.2 (hstep i k hk ω hω)

end Anderson.Split
