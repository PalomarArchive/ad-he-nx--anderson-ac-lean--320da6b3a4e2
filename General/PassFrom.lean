module

public import General.PortPass
public import General.Enlarge
public import General.BeginFrom

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial sweep with the true product law. The threshold is chosen
before the energy or volume. Every surviving site has the expected
potential and every block has the uniform conditional failure estimate.
The matrix conclusion takes the remaining spatial hypotheses explicitly. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {P : Law} {d m : ℕ} {g H C A : ℝ} (W : Split P (rarity d))

def RareBlocks (T : ∀ j : Block d m g, PreScore j C) (a : ℝ) : Prop :=
  ∀ j, ∀ U, MeasurableSet[blocks d m g (number j)] U →
  (W.random (ranks capacity) _).real (U ∩ (T j).rejected) ≤
    (W.random (ranks capacity) _).real U * S78.birthBound a (startDepth g+1)

def MatrixPass (G : PortCover d m g H (4*A)) (T : ∀ j : Block d m g, PreScore j (4*A))
    (E : ℝ) (r : ℂ) (c p A₀ : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∃ D : Data (Torus d m),
      D.B = W.physical d m g ω - (E:ℂ) • 1 ∧ D.r = (fun _ => r) ∧ D.t = initial g m ∧
      D.ξ = (fun i => g * W.sample (ω.2 i)) ∧ D.p = p ∧
      D.Initial A₀ (Data.lattice d m) (Data.coarse d m D.t) ∧
      D.Initial A (Data.lattice d m) (Data.coarse d m D.t) ∧
      (ShellBounds d H G.dist → G.Comparable D → G.Decay T ω D c →
       Comparison T ω D G.monitors → Output A T ω D)

theorem initial_from_fourier {e₂ : ℝ} (h : Split.FourierData d e₂) (hd : 3 ≤ d) :
    ∃ p A₀ : ℝ, 0 < p ∧ 1 ≤ A₀ ∧ ∀ A ≥ A₀, ∀ H ≥ (1:ℝ), ∀ c > (0:ℝ),
    ∃ a > 0, ∃ δ > 0, ∀ g, 0 < g → g < δ →
    ∀ m : ℕ, ∀ hm : 4*startDepth g ≤ m, ∀ E ∈ energyWindow d e₂,
    ∃ r : ℂ, ∀ (G : PortCover d m g H (4*A)),
      ∃ hc : 0 ≤ 4*A,
        let T := passScores G E r (by omega) hc
        (∀ j, (T j).Admissible) ∧
        (∀ ω, Potential.Tracks W g ω.2 (startDepth g) (firstState T ω)) ∧
        RareBlocks W T a ∧ MatrixPass W G T E r c p A₀ := by
  obtain ⟨u,p,A₀,hu,hp,hA₀,hstart⟩ := begin_from_fourier hd h
  refine ⟨p,A₀,hp,hA₀,?_⟩
  intro A hA H hH c hc
  have ha := hA₀.trans hA
  have ha' : 1 ≤ 4*A := by linarith
  obtain ⟨w,hw,hpass⟩ := port_pass (show 1 ≤ d by omega) ha hH hc
  obtain ⟨a,ha'',v,hv,hrare⟩ := preliminary_screened (m := 0) (g := 0) W (by omega) ha'
  refine ⟨a,ha'',min u (min v (min ((4:ℝ)⁻¹^2) (min 1 (w/2)))),
    lt_min hu (lt_min hv (lt_min (by norm_num) (lt_min zero_lt_one (by positivity)))),?_⟩
  intro g hg hs m hm E hE
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₄
  have hn := depth_growth 2 hg h₅.le
  have hm' : startDepth g ≤ m := by omega
  obtain ⟨r,hr⟩ := hstart g hg h₁ m hm E hE
  refine ⟨r,fun G => ?_⟩
  let T := passScores G E r hm' (zero_le_one.trans ha')
  refine ⟨zero_le_one.trans ha',pass_admissible G E r hm' (zero_le_one.trans ha'),fun ω => first_tracks T ω W hm',?_,?_⟩
  · intro j U hU
    exact hrare g hg h₃ m hm E r (fun j => (G.monitors j).panel) j U hU
  · filter_upwards [hr W] with ω hω
    obtain ⟨D,hB,hr',ht,hv,hp',hinit,_⟩ := hω
    have hi := hinit.enlarge hA₀ hA
    have ht' : D.t < w := by rw [ht]; exact initial_short hw hg h₆ hm'
    refine ⟨D,hB,hr',ht,hv,hp',hinit,hi,?_⟩
    exact hpass G ω D hg (lt_min_iff.mp h₆).1.le hn hm ht'
      (matches_all T E r ω D W hm' hB hv hr' ht) hi

end Anderson.Scheduling
