module

public import General.SweepConstruction

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Histories may contain a countable choice of active sets, anchors,
retry counts, or ordering jobs. Condition once more on this discrete
choice. Summing the separate estimates leaves the same failure rate. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Set Function AndersonAC.S78 AndersonAC.AgentS45
open scoped ENNReal

theorem parts_bound {Ω K : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Countable K] {c : ℝ} (hc : 0 ≤ c)
    {A F : Set Ω} (r : K → Set Ω) (hr : ∀ i, MeasurableSet (r i))
    (hd : Pairwise (Disjoint on r)) (hs : (⋃ i, r i) ⊆ A)
    (hu : A ∩ F ⊆ ⋃ i, r i ∩ F)
    (hb : ∀ i, μ.real (r i ∩ F) ≤ μ.real (r i) * c) :
    μ.real (A ∩ F) ≤ μ.real A * c := by
  have he (S : Set Ω) : ENNReal.ofReal (μ.real S) = μ S :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg measureReal_nonneg hc),
    he,ENNReal.ofReal_mul measureReal_nonneg,he]
  refine (measure_mono hu).trans ((measure_iUnion_le _).trans ?_)
  calc
    (∑' i, μ (r i ∩ F)) ≤ ∑' i, μ (r i) * ENNReal.ofReal c := by
      apply ENNReal.tsum_le_tsum
      intro i
      have hh := ENNReal.ofReal_le_ofReal (hb i)
      rwa [he,ENNReal.ofReal_mul measureReal_nonneg,he] at hh
    _ = μ (⋃ i, r i) * ENNReal.ofReal c := by
      rw [measure_iUnion hd hr,ENNReal.tsum_mul_right]
    _ ≤ _ := mul_le_mul_left (measure_mono hs) _

variable {α : Type} [MeasurableSpace α] {d m : ℕ} {P : Law}
variable (W : Split P (rarity d)) (Q : Measure α) [IsProbabilityMeasure Q]

def Partitioned (D : ℕ) (C g : ℝ) (n : ℕ)
    (A F : Set (Experiment α (Torus d m))) : Prop :=
  ∃ (K : Type) (_ : Countable K) (r : K → Set (Experiment α (Torus d m))),
    (∀ i, MeasurableSet (r i)) ∧ Pairwise (Disjoint on r) ∧ (⋃ i, r i) ⊆ A ∧
    A ∩ F ⊆ ⋃ i, r i ∩ F ∧ ∀ i, W.Swept Q D C g n (r i) F

theorem partitioned_bound (D : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ g₀ > 0, ∀ g, 0 < g → g < g₀ → ∀ c : ℝ, 4*c ≤ eta →
    ∀ (m n : ℕ) (α : Type) [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
      (A F : Set (Experiment α (Torus d m))), W.Partitioned Q D C g n A F →
      (W.random Q _).real (A ∩ F) ≤ (W.random Q _).real A * birthBound c n := by
  obtain ⟨Z,hZ,u,hu,H⟩ := W.physical_monitor_cover hC
  obtain ⟨v,hv,G⟩ := raw_cover_bound D 16 (hC.trans hZ)
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro g hg hs c hc m n α _ Q _ A F h
  obtain ⟨K,hK,r,hr,hd,hs',hh,hw⟩ := h
  letI : Countable K := hK
  obtain ⟨hgu,hgv⟩ := lt_min_iff.mp hs
  apply parts_bound (Real.exp_pos _).le r hr hd hs' hh
  intro i
  rcases hw i with he|hT
  · rw [Set.disjoint_iff_inter_eq_empty.mp he,measureReal_empty]
    exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  by_cases hp : 0 < (W.random Q _).real (r i)
  · obtain ⟨j,hj,hm,hn,ht⟩ := hT hp
    exact G g hg hgv j m n hj hm hn c hc P _ W α Q _ _ _ (hr i)
      (fun _ => H g hg hgu j m hj hm α Q _ _ _ D (hr i) hp ht)
  · have hz := le_antisymm (not_lt.mp hp) measureReal_nonneg
    rw [hz,zero_mul]
    exact (measureReal_mono inter_subset_left).trans hz.le

end Anderson.Split
