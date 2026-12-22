module

public import General.Continuation
public import General.PassFrom
public import General.StageConstruction
public import General.JointInput

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Residual requirements after the constructed one-port sweep.
The cover is chosen without seeing a sample. The continuation may rely
on the result of the preliminary sweep, including the conditional law
of its untouched inputs, and must construct the later phases. -/
noncomputable section
namespace Anderson
open MeasureTheory Scales Split Scheduling Set AndersonAC Filter OAI.Anderson

namespace Scheduling
variable {P : Law} {d m : ℕ} {g H A : ℝ} (W : Split P (rarity d))
variable (G : PortCover d m g H (4*A)) (T : ∀ j : Block d m g, PreScore j (4*A))

def PhysicalData (E : ℝ) (r : ℂ) (p : ℝ) (ω : Sample d m) (D : Sweep.Data (Torus d m)) :=
  D.B = W.physical d m g ω - (E:ℂ) • 1 ∧ D.r = (fun _ => r) ∧ D.t = initial g m ∧
  D.ξ = (fun i => g * W.sample (ω.2 i)) ∧ D.p = p ∧
  D.Initial A (Sweep.Data.lattice d m) (Sweep.Data.coarse d m D.t)

def SpatialEstimates (E : ℝ) (r : ℂ) (p c A₀ : ℝ) : Prop :=
  S45.ShellBounds d H G.dist ∧
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∀ D, PhysicalData (g := g) (A := A₀) W E r p ω D →
      G.Comparable D ∧ G.Decay T ω D c ∧ Comparison T ω D G.monitors

def ReadyToContinue (E : ℝ) (r : ℂ) (p : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∃ D, PhysicalData (g := g) (A := A) W E r p ω D ∧ Output A T ω D

theorem ready_to_continue {E p c A₀ : ℝ} {r : ℂ} (h : MatrixPass W G T E r c p A₀)
    (hs : SpatialEstimates W G T E r p c A₀) : ReadyToContinue W T E r p := by
  filter_upwards [h,hs.2] with ω hw he
  obtain ⟨D,h₁,h₂,h₃,h₄,h₅,h₀,h₆,hout⟩ := hw
  have hp : PhysicalData (g := g) (A := A) W E r p ω D := ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨ha,hb,hc⟩ := he D ⟨h₁,h₂,h₃,h₄,h₅,h₀⟩
  exact ⟨D,hp,hout hs.1 ha hb hc⟩

end Scheduling

def Following (e₂ : ℝ) :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∀ W : Split P (Split.rarity d), ∀ p > (0:ℝ), ∀ A₀ ≥ (1:ℝ),
    ∃ A H Ch c δ : ℝ, A₀ ≤ A ∧ 1 ≤ H ∧ (d:ℝ) ≤ Ch ∧ 0 < c ∧ 0 < δ ∧
    ∀ g, 0 < g → g < δ → ∃ b : S9.CertificateBounds,
    ∀ E ∈ energyWindow d e₂, ∀ᶠ m : ℕ in atTop,
    ∀ (hm : startDepth g ≤ m) (hc : 0 ≤ 4*A) (U : Anchors d m g) (r : ℂ),
    ∃ G : PortCover d m g H (4*A),
      let T := passScores G E r hm hc
      SpatialEstimates W G T E r p c A₀ ∧
      (ReadyToContinue W T E r p → ∃ R : Continuation W T U Ch,
        Nonempty (Finish (R.stages (pass_admissible G E r hm hc)) E b))

theorem Following.stages_of_fourier {e₂ : ℝ}
    (hf : ∀ d : ℕ, 3 ≤ d → Split.FourierData d e₂) (h : Following e₂) : StageConstruction e₂ := by
  intro d hd P hmean hvar W
  obtain ⟨p,A₀,hp,hA₀,H⟩ := initial_from_fourier W (hf d hd) hd
  obtain ⟨A,K,Ch,c,δ,hA,hK,hCh,hc,hδ,hrest⟩ := h d hd P hmean hvar W p hp A₀ hA₀
  obtain ⟨a,ha,v,hv,hfirst⟩ := H A hA K hK c hc
  refine ⟨4*A,Ch,min δ (min v ((4:ℝ)⁻¹^2)),by linarith,hCh,
    lt_min hδ (lt_min hv (by norm_num)),?_⟩
  intro g hg hs
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have hn := depth_growth 2 hg h₄.le
  obtain ⟨b,hb⟩ := hrest g hg h₁
  refine ⟨b,fun E hE => ?_⟩
  filter_upwards [hb E hE,eventually_ge_atTop (4*startDepth g)] with m hlast hm
  obtain ⟨r,hr⟩ := hfirst g hg h₃ m hm E hE
  have hm' : startDepth g ≤ m := by omega
  obtain ⟨U⟩ := anchors_exist (d := d) (by omega) (by omega) hm'
  have hc' : 0 ≤ 4*A := by linarith
  obtain ⟨G,hs',hnext⟩ := hlast hm' hc' U r
  obtain ⟨_,_,_,_,hpass⟩ := hr G
  obtain ⟨R,hfin⟩ := hnext (ready_to_continue W G _ hpass hs')
  exact ⟨R.stages (pass_admissible G E r hm' hc'),hfin⟩

theorem Following.tup0035_of_fourier {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (hf : ∀ d : ℕ, 3 ≤ d → Split.FourierData d e₂) (h : Following e₂) : TUP0035 := (h.stages_of_fourier hf).tup0035 he.1

end Anderson
