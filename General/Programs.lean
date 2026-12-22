module

public import General.Program
public import General.SpatialRows

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! This reduction uses the Fourier estimates and a program for each
branch. The program supplies the spatial estimates for the chosen
cover and the final diagonal comparison. -/
noncomputable section
namespace Anderson
open MeasureTheory Scales Split Scheduling Set AndersonAC Filter OAI.Anderson

def Programs (e₂ : ℝ) :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∀ W : Split P (Split.rarity d), ∀ p > (0:ℝ), ∀ A₀ ≥ (1:ℝ),
    ∃ A H Ch c δ : ℝ, A₀ ≤ A ∧ 1 ≤ H ∧ (d:ℝ) ≤ Ch ∧ 0 < c ∧ 0 < δ ∧
    ∀ g, 0 < g → g < δ → ∃ b : S9.CertificateBounds,
    ∀ E ∈ energyWindow d e₂, ∀ᶠ m : ℕ in atTop,
    ∀ (hm : startDepth g ≤ m) (hc : 0 ≤ 4*A) (U : Anchors d m g) (r : ℂ),
    ∃ G : PortCover d m g H (4*A),
      let T := passScores G E r hm hc
      SpatialRows W G T E r p c A₀ ∧
      (ReadyToContinue W T E r p → ∃ R : Schedule.Program W T U Ch, R.diagonal E b)

theorem Programs.following {e₂ : ℝ} (h : Programs e₂) : Following e₂ := by
  intro d hd P hmean hvar W p hp A₀ hA₀
  obtain ⟨A,H,Ch,c,δ,hA,hH,hCh,hc,hδ,hrest⟩ := h d hd P hmean hvar W p hp A₀ hA₀
  obtain ⟨u,hu,hrows⟩ := spatial_from_rows hA₀
  refine ⟨A,H,Ch,c,min δ u,hA,hH,hCh,hc,lt_min hδ hu,?_⟩
  intro g hg hs
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  obtain ⟨b,hb⟩ := hrest g hg hs₁
  refine ⟨b,fun E hE => ?_⟩
  filter_upwards [hb E hE,eventually_ge_atTop (4*startDepth g)] with m hw hm4
  intro hm ha U r
  obtain ⟨G,hsp,Hrun⟩ := hw hm ha U r
  refine ⟨G,hrows W G _ (by omega) hH hg hs₂ hm4 hsp,?_⟩
  intro hgo
  obtain ⟨R,hdiag⟩ := Hrun hgo
  have hd' : 1 ≤ d := by omega
  have hc' : 1 ≤ Ch := (show (1:ℝ) ≤ d by exact_mod_cast hd').trans hCh
  exact ⟨R.plan.continuation hd' hc',
    ⟨R.finish (pass_admissible G E r hm ha) hd' hc' hg hm hdiag⟩⟩

theorem Programs.tup0035 {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (hf : ∀ d : ℕ, 3 ≤ d → Split.FourierData d e₂) (h : Programs e₂) : TUP0035 :=
  h.following.tup0035_of_fourier he hf

end Anderson
