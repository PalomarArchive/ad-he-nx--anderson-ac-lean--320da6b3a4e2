module

public import General.Programs
public import General.PhysicalCover
public import General.RetryBranch
public import General.JointInput

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! This reduction uses the physical torus metric.
It takes the free-resolvent estimates and the construction of
the tiled programs as hypotheses. -/
noncomputable section
namespace Anderson
open MeasureTheory Scales Split Scheduling Set AndersonAC Filter OAI.Anderson

def TiledPrograms (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∀ W : Split P (Split.rarity d), ∀ p > (0:ℝ), ∀ A₀ ≥ (1:ℝ),
    ∀ B ≥ (1:ℝ), ∃ H ≥ B, ∀ A₁ ≥ A₀,
    ∃ A Ch c δ : ℝ, A₁ ≤ A ∧ (d:ℝ) ≤ Ch ∧ 0 < c ∧ 0 < δ ∧
    ∀ g, ∀ hg : 0 < g, ∀ hs : g ≤ 1, g < δ → ∃ b : S9.CertificateBounds,
    ∀ E ∈ energyWindow d e₂, ∀ᶠ m : ℕ in atTop,
    ∀ (hm : startDepth g ≤ m) (hc : 0 ≤ 4*A) (U : Anchors d m g) (r : ℂ),
    ∃ L : Layout d m g H, ∀ (hH : 1 ≤ H) (hA : 8 * H * 4^(6*d) ≤ 4*A),
      let G := L.cover hH hA hg hs hm
      let T := passScores G E r hm hc
      (∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
        ∀ D, PhysicalData (g := g) (A := A₀) W E r p ω D →
        G.Comparable D ∧ G.Decay T ω D c ∧ PrefixRows T ω D) ∧
      (ReadyToContinue W T E r p → ∃ R : Schedule.Program W T U Ch, R.diagonal E b)

theorem TiledPrograms.programs {e₂ : ℝ} (h : TiledPrograms e₂) : Programs e₂ := by
  intro d hd P hmean hvar W p hp A₀ ha
  obtain ⟨B,hB,hshell⟩ := physical_shell d
  obtain ⟨H,hH,hh⟩ := h d hd P hmean hvar W p hp A₀ ha B hB
  obtain ⟨A₁,h₁,hcap⟩ := choose_capacity d H A₀
  obtain ⟨A,Ch,c,δ,hA,hCh,hc,hδ,hrest⟩ := hh A₁ h₁
  have hH' := hB.trans hH
  obtain ⟨hk,he,hr⟩ := hcap A hA
  refine ⟨A,H,Ch,c,min 1 δ,h₁.trans hA,hH',hCh,hc,lt_min zero_lt_one hδ,?_⟩
  intro g hg hs
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  obtain ⟨b,hb⟩ := hrest g hg hs₁.le hs₂
  refine ⟨b,fun E hE => ?_⟩
  filter_upwards [hb E hE] with m hw
  intro hm ha' U r
  obtain ⟨L,hL⟩ := hw hm ha' U r
  obtain ⟨hsp,hgo⟩ := hL hH' hr
  exact ⟨L.cover hH' hr hg hs₁.le hm,
    ⟨hk,he,L.canonical hH' hr hg hs₁.le hm,hshell H hH m,hsp⟩,hgo⟩

/-- This type displays the two remaining inputs for the physical-cover route. -/
theorem TiledPrograms.tup0035 {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (hf : ∀ d : ℕ, 3 ≤ d → Split.FourierData d e₂) (h : TiledPrograms e₂) : TUP0035 :=
  h.programs.tup0035 he hf

end Anderson
