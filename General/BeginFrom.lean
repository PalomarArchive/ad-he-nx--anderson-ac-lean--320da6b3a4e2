module

public import General.TagPrestate
public import General.FourierData

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial theorem uniform over the decisions of the algorithm.
The exceptional null set does not depend on the accepted tiles. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Split Scales Sweep AndersonAC OAI.Anderson

theorem begin_from_fourier {d : ℕ} (hd : 3 ≤ d) {e₂ : ℝ} (h : Split.FourierData d e₂) :
    ∃ (δ c A : ℝ), 0 < δ ∧ 0 < c ∧ 1 ≤ A ∧
    ∀ g, 0 < g → g < δ →
    ∀ m : ℕ, 4*startDepth g ≤ m → ∀ E ∈ energyWindow d e₂,
    ∃ r : ℂ, ∀ {P : Law} (W : Split P (rarity d)),
    ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m), ∃ D : Data (Torus d m),
      D.B = W.physical d m g ω - (E:ℂ) • 1 ∧ D.r = (fun _ => r) ∧ D.t = initial g m ∧
      D.ξ = (fun i => g * W.sample (ω.2 i)) ∧ D.p = c ∧
      D.Initial A (Data.lattice d m) (Data.coarse d m D.t) ∧ GoodPrefixes ω g A D := by
  obtain ⟨cut,c,A,hcut,hc,hA,hstart⟩ := Split.start_of_fourier h hd
  obtain ⟨u,hu,H⟩ := all_prefixes hA
  refine ⟨min ((4:ℝ)⁻¹^(max cut 2)) (min (1/2) u),c,A,lt_min (by positivity)
    (lt_min (by norm_num) hu),hc,hA,?_⟩
  intro g hg hs m hm E hE
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have hn := depth_growth (max cut 2) hg h₁.le
  have hsmall : g ≤ 1 := by linarith
  obtain ⟨r,hr⟩ := hstart g hg hsmall (by omega) m hm E hE
  refine ⟨r,?_⟩
  intro P W
  filter_upwards [hr W (ranks capacity)] with ω hw
  obtain ⟨D,hB,hr',ht,hv,hp,hinit⟩ := hw
  refine ⟨D,hB,hr',ht,hv,hp,hinit,H (by omega) hg hsmall (by omega) hm ω D ?_ hinit⟩
  have hh : height g m ≤ g^2 := by
    rw [height_eq (show startDepth g ≤ m by omega)]
    simpa [Scales.residual] using residual_antitone g (Nat.zero_le (m-startDepth g))
  rw [ht,initial]
  nlinarith

end Anderson.Scheduling
