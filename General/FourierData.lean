module

public import General.FormInputs

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The exact non-random Fourier input used for the initial sweep.
It involves only the free resolvent, the full-torus stage estimates
and the inverse discrete Laplacian. No sweep or randomness is assumed. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Sweep AndersonAC OAI.Anderson Matrix
open scoped Matrix.Norms.L2Operator
variable {d m : ℕ}

def FourierData (d : ℕ) (e₂ : ℝ) : Prop :=
    ∃ (cut : ℕ) (c A : ℝ), 1 ≤ cut ∧ 0 < c ∧ 1 ≤ A ∧
    ∀ g, 0 < g → g ≤ 1 → cut ≤ startDepth g →
    ∀ m : ℕ, 4*startDepth g ≤ m → ∀ E ∈ energyWindow d e₂,
    ∃ (r : ℂ) (s : S78.Endpoint (Torus d m)) (CP cL CL C₀ : ℝ),
      CP ≤ A ∧ 1/c ≤ A ∧ CL ≤ A ∧ s.active = Finset.univ ∧
      Start d m E (initial g m) c CP r s.g ∧
      S78.StageBounds d m (startDepth g) (startDepth g) (factor g)
        c CP cL CL C₀ s (fun _ => r) ∧
      ∀ y, S45.neutral y → Data.lattice d m y ≤
        A * S45.power (S45.l1 y) (4/3) * S45.power (S45.l2sq y) (1/3)

theorem initial_small {g : ℝ} (hg : 0 < g) (hs : g ≤ 1) (hn : 1 ≤ startDepth g)
    (hm : startDepth g ≤ m) : initial g m ≤ 1 := by
  obtain ⟨hp,hl,_⟩ := initial_bracket hg hs hm
  have h4 : (4 : ℝ) ^ 1 ≤ 4 ^ startDepth g :=
    pow_le_pow_right₀ (by norm_num) hn
  have h1 : (1:ℝ) ≤ (initial g m)⁻¹ := by linarith
  rw [← one_div,le_div_iff₀ hp,one_mul] at h1
  exact h1

theorem start_of_fourier {e₂ : ℝ} (h : FourierData d e₂) (hd : 3 ≤ d) :
    ∃ (cut : ℕ) (c A : ℝ), 1 ≤ cut ∧ 0 < c ∧ 1 ≤ A ∧
    ∀ g, 0 < g → g ≤ 1 → cut ≤ startDepth g →
    ∀ m : ℕ, 4*startDepth g ≤ m → ∀ E ∈ energyWindow d e₂,
    ∃ r : ℂ, ∀ {α : Type} [MeasurableSpace α] {P : Law} {p : ℝ}
      (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q],
    ∀ᵐ ω ∂W.random Q (Torus d m), ∃ D : Sweep.Data (Torus d m),
      D.B = W.physical d m g ω - (E:ℂ) • 1 ∧ D.r = (fun _ => r) ∧ D.t = initial g m ∧
      D.ξ = (fun i => g * W.sample (ω.2 i)) ∧ D.p = c ∧
      D.Initial A (Data.lattice d m) (Data.coarse d m D.t) := by
  obtain ⟨cut,c,A,hcut,hc,ha,hstart⟩ := h
  refine ⟨cut,c,A,hcut,hc,ha,?_⟩
  intro g hg hs hn m hm E hE
  obtain ⟨r,s,CP,cL,CL,C₀,hb,hc',hl,hactive,hstart',hstage,hfour⟩ :=
    hstart g hg hs hn m hm E hE
  refine ⟨r,?_⟩
  intro α _ P p W Q _
  filter_upwards [W.start_bounds Q hg hc hb hc' hstart'] with ω hw
  obtain ⟨D,hB,hr,ht,hv,hp,hG,hbroad,hready,hcon⟩ := hw
  refine ⟨D,hB,hr,ht,hv,hp,?_⟩
  rw [← hr] at hstage
  exact D.initial_from_stage (by omega) hg hs ha (by omega) (by omega)
    (initial_small hg hs (by omega) (by omega)) hl ht hbroad hready hcon hactive
    hG.symm hstage hfour

end Anderson.Split
