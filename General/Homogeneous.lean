module

public import General.PhysicalSweep
public import General.PreInputs

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Identification of the random sweep at time zero with the homogeneous
initialization problem. The same inverse works for all realizations. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Sweep AndersonAC OAI.Anderson Matrix
open scoped Matrix.Norms.L2Operator

variable {α : Type} [MeasurableSpace α] {d m : ℕ} {P : Law} {p : ℝ} (W : Split P p)

def homogeneous (d m : ℕ) (E t : ℝ) (r : ℂ) : S45.CMat (Torus d m) :=
  periodicHamiltonian 0 (fun _ => ⟨0, by norm_num⟩) - (E : ℂ) • 1 -
    (t : ℂ) • Matrix.diagonal (fun _ => r)

theorem initial_matrix {g E : ℝ} {r : ℂ} (ω : Experiment α (Torus d m))
    (D : Sweep.Data (Torus d m)) (hB : D.B = W.physical d m g ω - (E:ℂ) • 1)
    (hv : D.ξ = fun i => g * W.sample (ω.2 i)) (hr : D.r = fun _ => r) :
    D.full Finset.univ = homogeneous d m E D.t r := by
  have he : W.physical d m 0 ω = periodicHamiltonian 0 (fun _ => ⟨0, by norm_num⟩) := by
    ext x y
    simp [physical,periodicHamiltonian]
  rw [W.first_full ω D hB hv,he,hr,homogeneous]

theorem initial_entries {g E : ℝ} {r : ℂ} (ω : Experiment α (Torus d m))
    (D : Sweep.Data (Torus d m)) (hB : D.B = W.physical d m g ω - (E:ℂ) • 1)
    (hv : D.ξ = fun i => g * W.sample (ω.2 i)) (hr : D.r = fun _ => r)
    {G : S45.CMat (Torus d m)} (hi : Blueprint.twoSidedInverse (homogeneous d m E D.t r) G) :
    (D.live Finset.univ).g = G ∧ D.initialState.g = G := by
  have he : (D.full Finset.univ)⁻¹ = G := by
    rw [W.initial_matrix ω D hB hv hr]
    exact Matrix.inv_eq_right_inv hi.1
  have hl : (D.live Finset.univ).g = G := by
    ext x y
    rw [D.live_entry (Finset.mem_univ _) (Finset.mem_univ _),he]
  refine ⟨hl,?_⟩
  ext x y
  change S45.mask Finset.univ (D.live Finset.univ).g x y = _
  simp [S45.mask,S45.pad,S45.restrict,hl]

structure Start (d m : ℕ) (E t c C : ℝ) (r : ℂ) (G : S45.CMat (Torus d m)) : Prop where
  bounded : ‖r‖ ≤ C
  lower : c ≤ r.im
  inverse : Blueprint.twoSidedInverse (homogeneous d m E t r) G
  fixed : ∀ i, G i i = r
  kernel : Blueprint.opNorm (Blueprint.entrywiseSquare ((Real.sqrt t : ℂ) • G)) ≤ 1 / 10
  fourth : ∀ i, (∑ j, ‖(Real.sqrt t : ℂ) * G i j‖ ^ 4) ≤
    (1 / 10 : ℝ) * t ^ (1 + (1 / 100 : ℝ))

theorem start_scale (g : ℝ) (m : ℕ) :
    scaleHeight (startDepth g) (factor g) + scaleHeight m (factor g) = initial g m := by
  rw [← level_start,level_formula le_rfl]
  rfl

theorem initialization {e₂ : ℝ} (h : Blueprint.InitializationInput e₂)
    (hd : 3 ≤ d) :
    ∃ (cutoff : ℕ) (c C : ℝ), 0 < c ∧ c ≤ C ∧
    ∀ g, 0 < g → g ≤ 1 → cutoff ≤ startDepth g →
    ∀ m : ℕ, 4*startDepth g ≤ m → ∀ E ∈ energyWindow d e₂,
    ∃ r G, Start d m E (initial g m) c C r G := by
  obtain ⟨cut,c,C,hc,hC,hinit⟩ := h d hd
  refine ⟨cut,c,C,hc,hC,?_⟩
  intro g hg hs hn m hm E hE
  have hh := hinit _ _ hn hm _ (factor_range hg hs) E hE
  rw [start_scale] at hh
  obtain ⟨r,G,hr,hl,hi,hf,hk,h4⟩ := hh
  exact ⟨r,G,hr,hl,hi,hf,hk,h4⟩

end Anderson.Split
