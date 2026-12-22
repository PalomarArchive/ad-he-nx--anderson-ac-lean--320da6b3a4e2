module

public import General.Layout

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! No separate shell bound, coordinate size estimate or comparison
form on a random subset is required when the cover uses the physical
distance. The constants are selected before the volume or energy. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep MeasureTheory AndersonAC OAI.Anderson

variable {P : Law} {d m : ℕ} {g H A : ℝ} (W : Split P (rarity d))
variable (L : Layout d m g H)

theorem physical_cover (d : ℕ) (A₀ : ℝ) :
    ∃ B, 1 ≤ B ∧ ∀ H ≥ B, ∃ A₁ ≥ A₀, ∀ A ≥ A₁,
    ∀ {g : ℝ} {m : ℕ}, 0 < g → g ≤ 1 → startDepth g ≤ m →
    ∀ L : Layout d m g H, ∃ G : PortCover d m g H (4*A),
      G.dist = S78.physicalDistance d m ∧
      (∀ j, G.boxes.tile (G.order.symm j) = L.boxes.tile (L.order.symm j)) ∧
      G.usesSpatial ∧
      ∀ {P : Law} (W : Split P (rarity d)) (T : ∀ j : Block d m g, PreScore j (4*A))
        (E : ℝ) (r : ℂ) (p c : ℝ),
      (∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
        ∀ D, PhysicalData (g := g) (A := A₀) W E r p ω D →
        G.Comparable D ∧ G.Decay T ω D c ∧ PrefixRows T ω D) →
      SpatialRows W G T E r p c A₀ := by
  obtain ⟨B,hB,hshell⟩ := physical_shell d
  refine ⟨B,hB,?_⟩
  intro H hH
  obtain ⟨A₁,ha,hcap⟩ := choose_capacity d H A₀
  refine ⟨A₁,ha,?_⟩
  intro A hA g m hg hs hm L
  obtain ⟨h₁,h₂,h₃⟩ := hcap A hA
  have hh := hB.trans hH
  have hu := L.canonical hh h₃ hg hs hm
  exact ⟨L.cover hh h₃ hg hs hm,rfl,fun _ => rfl,hu,
    fun _ _ _ _ _ _ h => ⟨h₁,h₂,hu,hshell H hH m,h⟩⟩

end Anderson.Scheduling
