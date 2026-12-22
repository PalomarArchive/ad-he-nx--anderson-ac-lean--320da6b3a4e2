module

public import General.Following
public import General.PortComparison

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! It suffices to compare one initial form, prove spatial decay and
bound the inverse row norm through each admissible prefix. The Fourier
constant is retained separately from the monitoring constant. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep MeasureTheory AndersonAC OAI.Anderson

variable {P : Law} {d m : ℕ} {g H A : ℝ} (W : Split P (rarity d))
variable (G : PortCover d m g H (4*A)) (T : ∀ j : Block d m g, PreScore j (4*A))

def SpatialRows (E : ℝ) (r : ℂ) (p c A₀ : ℝ) : Prop :=
  H^2 * (2*A₀^2) ≤ 4*A ∧ 2*H ≤ 4*A ∧ G.usesSpatial ∧ S45.ShellBounds d H G.dist ∧
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∀ D, PhysicalData (g := g) (A := A₀) W E r p ω D →
      G.Comparable D ∧ G.Decay T ω D c ∧ PrefixRows T ω D

theorem spatial_from_rows {A₀ : ℝ} (ha : 1 ≤ A₀) :
    ∃ u > 0, ∀ {d m : ℕ} {g H A E p c : ℝ} {r : ℂ} {P : Law}
      (W : Split P (rarity d)) (G : PortCover d m g H (4*A))
      (T : ∀ j : Block d m g, PreScore j (4*A)),
    1 ≤ d → 1 ≤ H → 0 < g → g < u → 4 * startDepth g ≤ m →
    SpatialRows W G T E r p c A₀ → SpatialEstimates W G T E r p c A₀ := by
  obtain ⟨v,hv,hh⟩ := comparison_from_rows ha
  refine ⟨min ((4:ℝ)⁻¹^2) (min 1 (v/2)),lt_min (by norm_num)
    (lt_min zero_lt_one (by positivity)),?_⟩
  intro d m g H A E p c r P W G T hd hH hg hs hm h
  obtain ⟨hk,hh',hu,hsh,hrest⟩ := h
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp hs
  have hn := depth_growth 2 hg ht1.le
  have hsmall := initial_short hv hg ht2 (m := m) (by omega)
  refine ⟨hsh,?_⟩
  filter_upwards [hrest] with ω hw
  intro D hD
  obtain ⟨hc,hdec,hrow⟩ := hw D hD
  obtain ⟨_,_,he,_,_,hinit⟩ := hD
  exact ⟨hc,hdec,hh hd hg (lt_min_iff.mp ht2).1.le hn hm G T ω D
    (by rw [he]; exact hsmall) he (zero_lt_one.trans_le hH) hk hh' hinit hu hc hrow⟩

end Anderson.Scheduling
