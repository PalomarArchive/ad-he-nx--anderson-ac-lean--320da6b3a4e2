module

public import General.ConcreteStart
public import General.ConcreteComparisonRestart

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Run the deletion pass and repair the diagonal before exposing the first
ordinary increment. The repair uses only the original score budget.
-/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson MeasureTheory Scales

variable {P : Law} {d : ℕ} {e₂ : ℝ}

set_option maxHeartbeats 1600000 in
theorem first_sweep (hd : 3 ≤ d) (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (W : Split P (rarity d)) :
    ∃ (A K p a δ : ℝ), 1 ≤ A ∧ A ≤ K ∧ 0 < p ∧ 0 < a ∧ 0 < δ ∧
    ∀ g, 0 < g → g < δ → ∀ m : ℕ, 4 * startDepth g ≤ m →
    ∀ E ∈ energyWindow d e₂, ∃ r : ℂ, ∀ C ≥ 4*A,
      ∃ T : ∀ i : Block d m g, PreScore i C, Prepared W A E p a r T ∧
        ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
          Reentry E (initial g m) K (firstState T ω) := by
  obtain ⟨A,p,a,u,hA,hp,ha,hu,hdel⟩ := deletion_sweep hd he W
  obtain ⟨K,hK,v,hv,hreset⟩ :=
    reentry_of_resolvent S3.bottomResolvent_proof S3.largeSymbolDecayW_proof hd he hA (4*A)
  refine ⟨A,K,p,a,min u v,hA,hK,hp,ha,lt_min hu hv,?_⟩
  intro g hg hs m hm E hE
  obtain ⟨hgu,hgv⟩ := lt_min_iff.mp hs
  obtain ⟨r,hr⟩ := hdel g hg hgu m hm E hE
  obtain ⟨T,hT⟩ := hr (4*A) le_rfl
  refine ⟨r,fun C hC => ⟨_,hT.enlarge (by linarith) hC,?_⟩⟩
  filter_upwards [hT.matrix] with ω hw
  obtain ⟨D,hD,ho⟩ := hw
  exact hreset hg hgv hm E hE W r p T ω D hD ho

end Anderson.Scheduling
