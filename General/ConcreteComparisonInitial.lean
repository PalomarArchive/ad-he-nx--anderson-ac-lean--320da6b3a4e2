module

public import General.ConcreteComparisonSnapshot
public import General.Startup

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Retain the uniform Fourier constants when passing to the actual
physical data. The load may already be supported on a strict subset
of the torus. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep Split AndersonAC S78 AgentS78

variable {d m : ℕ} {cP CP cL CL C₀ A g E p : ℝ} {D : Data (Torus d m)}
  {r z : ℂ} {P : Law} {W : Split P (rarity d)} {ω : Sample d m}

structure Initial (D : Data (Torus d m)) (cP CP cL CL C₀ : ℝ) : Prop where
  margins : Margins D.initialState D.t
  broad : ∀ i, cP ≤ (D.r i).im ∧ ‖D.r i‖ ≤ CP
  forms : ∀ L : Finset (Torus d m), ∀ y, neutral L y →
    let X := D.initialState.X D.t y
    let W := Data.lattice d m y
    cL * (D.t * D.t) * W ≤ X ∧
    X ≤ C₀ * (∑ i ∈ L, (y i) ^ 2) + CL * (D.t * D.t) * W ∧
    X ≤ (1 + D.t ^ (0.005 * S78.delta)) * (∑ i ∈ L, (y i) ^ 2 / (D.r i).im ^ 2) +
      CL * D.t * W

theorem initial_of_fourier (hA : 1 ≤ A) (hg : 0 < g) (hcP : 0 < cP)
    (hD : PhysicalData (g := g) (A := A) W E r p ω D)
    (hstart : Start d m E (initial g m) cP CP z (initialEndpoint d m E (initial g m) z).g)
    (hs : StageBounds d m (startDepth g) (startDepth g) (Scales.factor g) cP CP cL CL C₀
      (initialEndpoint d m E (initial g m) z) (fun _ => z)) :
    Initial D cP CP cL CL C₀ := by
  let s := initialEndpoint d m E (initial g m) z
  have ha : s.active = Finset.univ := rfl
  have ht := hD.2.2.1
  have hu : IsUnit (homogeneous d m E (initial g m) z) :=
    ⟨⟨_, s.g, hstart.inverse.1, hstart.inverse.2⟩, rfl⟩
  have hi : (freeState d m g E z).g = s.g := Matrix.inv_eq_right_inv hstart.inverse.1
  obtain ⟨_,hp,hv,hfix,_⟩ := hD.reference
  have hpos := (one_div_pos.mpr (zero_lt_one.trans_le hA)).trans_le hp
  have he : r = z := Comparison.fixed_unique hpos (hcP.trans_le hstart.lower) hv hu hfix
    (by rw [hi]; exact hstart.fixed) hg
  have hr : D.r = fun _ => z := hD.2.1.trans (by rw [he])
  have hg' : s.g = D.initialState.g := by rw [hD.free,he,hi]
  refine ⟨start_margins hA hg hcP hstart hD,?_,?_⟩
  · intro i
    rw [hr]
    exact ⟨hstart.lower,hstart.bounded⟩
  intro L y hy
  have hy' : neutral s.active y :=
    neutral_mono (by rw [ha]; exact Finset.subset_univ _) hy
  have h := hs.2.2.2.2.2.2 y hy'
  have heq : stageScale (Scales.factor g) (startDepth g) m = D.t := (start_scale g m).trans ht.symm
  have h₂ : (∑ i ∈ s.active, (y i)^2) = ∑ i ∈ L, (y i)^2 := by
    rw [ha, Finset.sum_subset (Finset.subset_univ L) (fun i _ hi => by simp [hy.1 i hi])]
  have h₃ : (∑ i ∈ s.active, (y i)^2 / (D.r i).im ^ 2) =
      ∑ i ∈ L, (y i)^2 / (D.r i).im ^ 2 := by
    rw [ha, Finset.sum_subset (Finset.subset_univ L) (fun i _ hi => by simp [hy.1 i hi])]
  rw [← hr,heq,D.initial_dual ha hg',h₂,h₃] at h
  exact h

theorem initial_uniform (hB : S3.BottomResolventStatement) (hLD : S3.LargeSymbolDecayWStatement)
    {e₂ : ℝ} (hd : 3 ≤ d) (he : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (hA : 1 ≤ A) :
    ∃ (cut : ℕ) (cP CP cL CL C₀ : ℝ), 1 ≤ cut ∧ 0 < cP ∧ cP ≤ CP ∧ 0 < cL ∧ 0 < CL ∧ 0 < C₀ ∧
    ∀ {g : ℝ} {m : ℕ}, 0 < g → g ≤ 1 → cut ≤ startDepth g → 4 * startDepth g ≤ m →
    ∀ E ∈ OAI.Anderson.energyWindow d e₂, ∀ {P : Law} (W : Split P (rarity d))
      (r : ℂ) (p : ℝ) (ω : Sample d m) (D : Data (Torus d m)),
    PhysicalData (g := g) (A := A) W E r p ω D → Initial D cP CP cL CL C₀ := by
  obtain ⟨cut,cP,CP,cL,CL,C₀,hcut,hc,hcp,hl,hcl,hC₀,hi⟩ :=
    initial_stage_strong hB hLD hd e₂ he
  refine ⟨cut,cP,CP,cL,CL,C₀,hcut,hc,hcp,hl,hcl,hC₀,?_⟩
  intro g m hg hs hn hm E hE P W r p ω D hD
  obtain ⟨ρ,_,hρ⟩ := hi _ hn m hm _ (Scales.factor_range hg hs)
  obtain ⟨_,hstage,_,hinv,hfix,hK,h4,_⟩ := hρ E hE
  have htime : stageScale (Scales.factor g) (startDepth g) m = initial g m := start_scale g m
  rw [htime] at hstage hinv hfix hK h4
  have h₀ := hstage.1 0 (Finset.mem_univ _)
  apply initial_of_fourier hA hg hc hD _ hstage
  refine ⟨h₀.2.2.2,h₀.2.1,?_,hfix,hK,h4⟩
  rw [homogeneous_eq]
  exact hinv

end Anderson.Scheduling.Recenter
