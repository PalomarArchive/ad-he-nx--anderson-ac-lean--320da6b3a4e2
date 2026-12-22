module

public import General.UniformSeedBase
public import General.ConcreteProgramMixed
public import General.Repair

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
For a fixed bound on the scalar input, both the monitor estimates
and the finite cover bound are chosen before the site distribution.
This gives a single disorder threshold for retries and mixed trials.
-/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Set Function AndersonAC.S78 AndersonAC.AgentS45
open scoped ENNReal

private theorem uniform_partitioned_bound {d : ℕ} (N : ℕ) {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) :
    ∃ g₀ > 0, ∀ {P : Law} (W : Split P (rarity d)), W.inputConstant = K →
    ∀ g, 0 < g → g < g₀ → ∀ c : ℝ, 4*c ≤ eta →
    ∀ (m n : ℕ) (α : Type) [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
      (A F : Set (Experiment α (Torus d m))), W.Partitioned Q N C g n A F →
      (W.random Q _).real (A ∩ F) ≤ (W.random Q _).real A * birthBound c n := by
  obtain ⟨Z,hZ,u,hu,H⟩ := uniform_physical_monitor_cover hC hK
  obtain ⟨v,hv,G⟩ := raw_cover_bound N 16 (hC.trans hZ)
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro P W hW g hg hs c hc m n α _ Q _ A F h
  obtain ⟨I,hI,r,hr,hd,hs',hh,hw⟩ := h
  let _ : Countable I := hI
  obtain ⟨hgu,hgv⟩ := lt_min_iff.mp hs
  apply parts_bound (Real.exp_pos _).le r hr hd hs' hh
  intro i
  rcases hw i with he|hT
  · rw [Set.disjoint_iff_inter_eq_empty.mp he,measureReal_empty]
    exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  by_cases hp : 0 < (W.random Q _).real (r i)
  · obtain ⟨j,hj,hm,hn,ht⟩ := hT hp
    exact G g hg hgv j m n hj hm hn c hc P _ W α Q _ _ _ (hr i)
      (fun _ => H W hW g hg hgu j m hj hm α Q _ _ _ N (hr i) hp ht)
  · have hz := le_antisymm (not_lt.mp hp) measureReal_nonneg
    rw [hz,zero_mul]
    exact (measureReal_mono inter_subset_left).trans hz.le

end Anderson.Split

namespace Anderson.Scheduling
open Scales Split MeasureTheory Function Set OAI.Anderson AndersonAC.AgentS45
open scoped Classical

theorem uniform_canRepair {d : ℕ} {H : ℝ} (R D : ℝ) (_hR : 0 < R) (_hD : 0 < D)
    (N : ℕ) (hH : 1 ≤ H) :
    ∃ t > 0, ∀ {P : Law} (W : Split P (rarity d)), P.R = R → W.τ.R = R → W.C = D →
    ∀ g, 0 < g → g < t → CanRepair W N g H := by
  have hK : 1 ≤ max (4*D) (2 * max 1 R) :=
    le_trans (by linarith [le_max_left (1:ℝ) R]) (le_max_right _ _)
  obtain ⟨t,ht,hb⟩ := uniform_partitioned_bound (d := d) N hH hK
  refine ⟨t,ht,?_⟩
  intro P W _ hw hD g hg hs m n T
  have hW : W.inputConstant = max (4*D) (2 * max 1 R) := by rw [inputConstant,hD,hw]
  have hc : 4*(eta/4) ≤ eta := by linarith
  have h := hb W hW g hg hs _ hc m n _ (ranks capacity) univ T.crossing
    (single_cover W MeasurableSet.univ
      (T.detect T.retained (B := T.crossing) inter_subset_right).swept)
  have he : AndersonAC.S78.birthBound (eta/4) n < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  by_contra! hfail
  rw [eq_univ_of_forall hfail,inter_univ,probReal_univ,one_mul] at h
  exact he.not_ge h

end Anderson.Scheduling

namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History Sweep
open AndersonAC.AgentS45
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem uniform_mixed_estimates {d : ℕ} {H C : ℝ} (R D : ℝ) (_hR : 0 < R) (_hD : 0 < D)
    (hC : 1 ≤ C) :
    ∃ t > 0, ∀ {P : Law} (W : Split P (rarity d)), P.R = R → W.τ.R = R → W.C = D →
    ∀ g, 0 < g → g < t → g ≤ 1 → 2 ≤ startDepth g →
    ∀ m : ℕ, ∀ (T : ∀ b : Block d m g, PreScore b H) (J : Journal d m),
    ∀ a c r, 4*c ≤ eta → 0 < r → 2*c ≤ r → RareBlocks W T c → mixed W J g C r →
    ∀ i, W.LocalEstimate (ranks capacity) g a c (process g T J) i := by
  have hK : 1 ≤ max (4*D) (2 * max 1 R) :=
    le_trans (by linarith [le_max_left (1:ℝ) R]) (le_max_right _ _)
  obtain ⟨t,ht,hb⟩ := uniform_partitioned_bound (d := d) (2*d) hC hK
  refine ⟨t,ht,?_⟩
  intro P W _ hw hD g hg ht' hs hn m T J a c r hc hr hcr hpre hm i
  have hW : W.inputConstant = max (4*D) (2 * max 1 R) := by rw [inputConstant,hD,hw]
  right
  intro A hA
  by_cases hi : i < count d m g
  · let j := blockAt d m g i
    have hj : number j = i := number_at hi
    have hh : MeasurableSet[blocks d m g (number j)] A := by
      rw [hj]
      change MeasurableSet[timeline g (J.process g) (J.link g) i] A at hA
      rwa [show timeline g (J.process g) (J.link g) i = blocks d m g i from ite_eq_left hi] at hA
    have he : (process g T J).event i = (T j).rejected := by rw [← hj,process,joined_early]
    rw [he,show (process g T J).scale i = startDepth g + 1 from ite_eq_left hi]
    exact hpre j A hh
  · change MeasurableSet[timeline g (J.process g) (J.link g) i] A at hA
    rw [timeline_after _ _ (by omega)] at hA
    simp only [process,joined,ite_eq_right hi]
    rcases hm (i-count d m g) with h|h
    · exact hb W hW g hg ht' c hc m _ _ (ranks capacity) A _
        (Branches.cover W (cell_branches W J h A hA))
    · exact heat_bound W J hg hs hn hr hcr h A hA

end Anderson.Scheduling.Schedule.Replay
