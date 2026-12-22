module

public import General.PreBirth
public import General.PhysicalMonitor

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Common thresholds for the tag test and for the stopped matrix estimates.
The first depends only on dimension. In the second, the contribution of the
law is confined to the bound on the scalar input. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Set OAI.Anderson Filter Topology
open AndersonAC.S45 AndersonAC.Monitor
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem uniform_ready {d : ℕ} (hd : 1 ≤ d) :
    ∃ t > 0, ∀ {P : Law} (W : Split P (rarity d)), ∀ g, 0 < g → g < t → W.Ready g := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_exponent hd)
  refine ⟨(4:ℝ)⁻¹ ^ (N+2),by positivity,?_⟩
  intro P W g hg hs m hm j hj S hS A hA
  have hn := depth_growth (N+2) hg hs.le
  have hs' : g ≤ 1 := hs.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hl := reach_lower hd hg hs' (show 2 ≤ startDepth g by omega) (m := m) (by omega)
  have hu := reach_upper hd hg hs' (show 2 ≤ startDepth g by omega) (m := m) (by omega)
  have hsize : (tile m (4^(6*startDepth g)) j).card = 4^(6*startDepth g*d) := by
    have hL : sideLength m = 4^(6*startDepth g) * 4^(20*m-6*startDepth g) := by
      rw [sideLength,← pow_add,Nat.add_sub_of_le (by omega)]
    rw [tile_size_of_mem hL (by positivity) hj,← pow_mul]
  have hR : reach d g m ≤ (tile m (4^(6*startDepth g)) j).card := by
    rw [hsize]
    exact (show reach d g m ≤ 4^(6*startDepth g) by omega).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hd))
  refine (W.first_test hd hS hA _).trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  unfold AndersonAC.S78.birthBound
  rw [Real.rpow_mul_natCast (by norm_num)]
  exact exp_tag_bound hR hsize (hN _ (by omega) _ hl)

theorem uniform_physical_monitor_cover {C Y : ℝ} (hC : 1 ≤ C) (hY : 1 ≤ Y) :
    ∃ Z : ℝ, C ≤ Z ∧ ∃ g₀ > 0,
    ∀ {P : Law} {p : ℝ} (W : Split P p), W.inputConstant = Y → ∀ g, 0 < g → g < g₀ → ∀ j m : ℕ, startDepth g ≤ j → j ≤ m →
    ∀ (α : Type) [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
      (ι : Type) [DecidableEq ι] [Fintype ι] (A F : Set (Experiment α ι)) (D : ℕ),
      MeasurableSet A → 0 < (W.random Q ι).real A →
      W.PhysicalMonitor Q D C g j m A F → W.RawCover Q D 16 Z (level g j m) A F := by
  obtain ⟨Z,hZ,u,hu,hr⟩ := step_rates hC hY
  refine ⟨Z,hZ,min (1/2) (min 1 u),lt_min (by norm_num) (lt_min zero_lt_one hu),?_⟩
  intro P p W hval g hg hs j m hj hm α _ Q _ ι _ _ A F D hA hp hw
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
  rw [hval]
  exact hr ht htu.1.le htu.2 hvar.1.le hvar.2.1 hvar.2.2 (hstep i k hk ω hω)

end Anderson.Split
