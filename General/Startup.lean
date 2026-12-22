module

public import General.FourierData
public import General.TorusCharge
public import AndersonAC.S3.InitializationPackage
public import AndersonAC.AgentS78.InitialStage

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial data for deleting the marked sites. All constants are chosen
before the coupling, the energy, the volume and the ordering law. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Sweep AndersonAC OAI.Anderson Matrix
open scoped Matrix.Norms.L2Operator
variable {d m : ℕ}

theorem homogeneous_eq (E t : ℝ) (r : ℂ) :
    homogeneous d m E t r =
      S3.initialMatrix (d := d) (L := sideLength m) E t r := by
  have hh : periodicHamiltonian (d := d) (m := m) 0 (fun _ => ⟨0, by norm_num⟩) =
      S3.freeHopping (d := d) (L := sideLength m) := by
    funext x y
    simp [periodicHamiltonian,S3.freeHopping,torusBasisVector,S3.basisStep]
    rfl
  rw [homogeneous,hh,S3.initialMatrix]
  ext i j
  by_cases hij : i = j <;> simp [hij] <;> ring

theorem fourier_data {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) (hd : 3 ≤ d) :
    FourierData d e₂ := by
  obtain ⟨cut,c,CP,cL,CL,C₀,hcut,hc,hcp,_,_,_,hi⟩ :=
    AgentS78.initial_stage_strong S3.bottomResolvent_proof S3.largeSymbolDecayW_proof hd e₂ he
  obtain ⟨F,hF,hfour⟩ := Data.single_charge hd
  let A := max 1 (max CP (max (1/c) (max CL F)))
  have ha : 1 ≤ A := le_max_left _ _
  have hb : CP ≤ A := le_max_of_le_right (le_max_left _ _)
  have hc' : 1/c ≤ A := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hl : CL ≤ A := le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_left _ _)))
  have hf : F ≤ A := le_max_of_le_right (le_max_of_le_right
    (le_max_of_le_right (le_max_right _ _)))
  refine ⟨cut,c,A,hcut,hc,ha,?_⟩
  intro g hg hs hn m hm E hE
  obtain ⟨ρ,_,hρ⟩ := hi _ hn m hm _ (factor_range hg hs)
  obtain ⟨_,hstage,_,hinv,hfix,hK,h4,hL⟩ := hρ E hE
  have htime : S78.stageScale (factor g) (startDepth g) m = initial g m := start_scale g m
  rw [htime] at hstage hinv hfix hK h4
  let G := S3.initialG (d := d) (L := sideLength m) E (initial g m) (ρ E)
  have h₀ := hstage.1 0 (Finset.mem_univ _)
  have hstart : Start d m E (initial g m) c CP (ρ E) G := by
    refine ⟨h₀.2.2.2,h₀.2.1,?_,hfix,hK,h4⟩
    rw [homogeneous_eq]
    exact hinv
  refine ⟨ρ E, AgentS78.initialEndpoint d m E (initial g m) (ρ E),
    CP,cL,CL,C₀,hb,hc',hl,rfl,hstart,hstage,?_⟩
  intro y hy
  rw [Data.lattice,hL y hy]
  refine (hfour m (by omega) y).trans ?_
  have h1 : 0 ≤ S45.power (S45.l1 y) (4/3) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) _
  have h2 : 0 ≤ S45.power (S45.l2sq y) (1/3) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf h1) h2

theorem startup {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) (hd : 3 ≤ d) :
    ∃ (cut : ℕ) (c A : ℝ), 1 ≤ cut ∧ 0 < c ∧ 1 ≤ A ∧
    ∀ g, 0 < g → g ≤ 1 → cut ≤ startDepth g →
    ∀ m : ℕ, 4*startDepth g ≤ m → ∀ E ∈ energyWindow d e₂,
    ∃ r : ℂ, ∀ {α : Type} [MeasurableSpace α] {P : Law} {p : ℝ}
      (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q],
    ∀ᵐ ω ∂W.random Q (Torus d m), ∃ D : Sweep.Data (Torus d m),
      D.B = W.physical d m g ω - (E:ℂ) • 1 ∧ D.r = (fun _ => r) ∧ D.t = initial g m ∧
      D.ξ = (fun i => g * W.sample (ω.2 i)) ∧ D.p = c ∧
      D.Initial A (Data.lattice d m) (Data.coarse d m D.t) := by
  exact start_of_fourier (fourier_data he hd) hd

end Anderson.Split
