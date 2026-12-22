module

public import General.ConcreteStart
public import General.ConcreteComparisonStrong

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The first accepted state has both inverse-form controls and a strict
contraction margin, uniformly for an enlarged monitoring budget.
-/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson MeasureTheory Scales

variable {P : Law} {d : ℕ} {e₂ : ℝ}

set_option maxHeartbeats 1600000 in
theorem first_seed (hd : 3 ≤ d) (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (W : Split P (rarity d)) :
    ∃ (A p a cP CP cL CL C₀ δ : ℝ), 1 ≤ A ∧ 0 < p ∧ 0 < a ∧
    0 < cP ∧ cP ≤ CP ∧ 0 < cL ∧ 0 < CL ∧ 4/cP^2+1 ≤ C₀ ∧ 0 < δ ∧
    ∀ g, 0 < g → g < δ → ∀ m : ℕ, 4 * startDepth g ≤ m →
    ∀ E ∈ energyWindow d e₂, ∃ r : ℂ, ∀ C ≥ 4*A,
      ∃ T : ∀ i : Block d m g, PreScore i C, Prepared W A E p a r T ∧
        ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
          Seed E g cP CP cL CL C₀ (firstState T ω) := by
  obtain ⟨A,p,a,u,hA,hp,ha,hu,hdel⟩ := deletion_sweep hd he W
  obtain ⟨cP,CP,cL,CL,C₀,v,hcP,hcp,hcL,hCL,hC₀,hv,hreset⟩ :=
    initialBounds_of_resolvent S3.bottomResolvent_proof S3.largeSymbolDecayW_proof hd he hA (4*A)
  refine ⟨A,p,a,cP,CP,cL,CL,C₀,min u v,hA,hp,ha,hcP,hcp,hcL,hCL,hC₀,lt_min hu hv,?_⟩
  intro g hg hs m hm E hE
  obtain ⟨hgu,hgv⟩ := lt_min_iff.mp hs
  obtain ⟨r,hr⟩ := hdel g hg hgu m hm E hE
  obtain ⟨T,hT⟩ := hr (4*A) le_rfl
  refine ⟨r,fun C hC => ⟨_,hT.enlarge (by linarith) hC,?_⟩⟩
  filter_upwards [hT.matrix] with ω hw
  obtain ⟨D,hD,ho⟩ := hw
  exact hreset hg hgv hm E hE W r p T ω D hD ho

end Anderson.Scheduling
