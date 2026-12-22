module

public import General.RawCover
public import General.TrialPlan

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A stopped monitor construction suffices to supply the chronological
slot estimates. The threshold is chosen before the torus size, the
realization of the retained history or the scheduling probability space. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales AndersonAC.S78 AndersonAC.AgentS45

variable {α : Type} [MeasurableSpace α] {d m : ℕ} {P : Law}
variable (W : Split P (rarity d)) (Q : Measure α) [IsProbabilityMeasure Q]

def Covered (D k : ℕ) (C g : ℝ) (n : ℕ)
    (A F : Set (Experiment α (Torus d m))) : Prop :=
  Disjoint A F ∨ (0 < (W.random Q _).real A →
    ∃ j : ℕ, startDepth g ≤ j ∧ j ≤ m ∧ n ≤ j+1 ∧ W.RawCover Q D k C (level g j m) A F)

def SlotCover (D k : ℕ) (C g : ℝ)
    (B : BirthProcess (Experiment α (Torus d m))) (i : ℕ) : Prop :=
  (∃ (j : Label d) (N : Set (Experiment α (Torus d m))),
    (startBox m g j).Nonempty ∧ B.scale i = startDepth g + 1 ∧
    B.event i ⊆ preTag m g j ∪ N ∧
    ∀ A, MeasurableSet[B.history i] A → Unseen (startBox m g j) A ∧
      W.Covered Q D k C g (startDepth g) A N) ∨
  (∀ A, MeasurableSet[B.history i] A → W.Covered Q D k C g (B.scale i) A (B.event i))

theorem local_of_cover (D k : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ g₀ > 0, ∀ g, 0 < g → g < g₀ →
    ∀ (d m : ℕ) (P : Law) (W : Split P (rarity d)) (α : Type)
      [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
      (B : BirthProcess (Experiment α (Torus d m))) (i : ℕ),
      W.SlotCover Q D k C g B i →
      ∀ a c : ℝ, 4*a ≤ eta → 4*c ≤ eta → W.LocalEstimate Q g a c B i := by
  obtain ⟨u,hu,h⟩ := raw_cover_bound D k hC
  refine ⟨u,hu,?_⟩
  intro g hg hs d m P W α _ Q _ B i hcov a c ha hc
  have he (n : ℕ) (b : ℝ) (hb : 4*b ≤ eta) (A F : Set (Experiment α (Torus d m)))
      (hA : MeasurableSet[B.history i] A) (hf : W.Covered Q D k C g n A F) :
      (W.random Q _).real (A ∩ F) ≤ (W.random Q _).real A * birthBound b n := by
    rcases hf with hd | hv
    · rw [Set.disjoint_iff_inter_eq_empty.mp hd,measureReal_empty]
      exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
    · by_cases hp : 0 < (W.random Q _).real A
      · obtain ⟨j,hj,hm,hn,hw⟩ := hv hp
        exact h g hg hs j m n hj hm hn b hb P _ W α Q _ A F (B.history.le i _ hA)
          (fun _ => hw)
      · have hz := le_antisymm (not_lt.mp hp) measureReal_nonneg
        rw [hz,zero_mul]
        exact (measureReal_mono Set.inter_subset_left).trans hz.le
  rcases hcov with ⟨j,N,hj,hi,hf,hc'⟩ | he'
  · exact Or.inl ⟨j,N,hj,hi,hf,fun A hA =>
      ⟨(hc' A hA).1,he _ _ ha A N hA (hc' A hA).2⟩⟩
  · exact Or.inr fun A hA => he _ _ hc A _ hA (he' A hA)

end Anderson.Split
