module

public import General.ConcreteComparisonGoal
public import General.ConcreteComparisonFirst
public import General.ConcreteDecayScale
public import General.Repair
public import General.PhysicalReplay

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Uniform choices for all ordinary and terminal split sweeps. The
layout, stopping budget and smallness threshold are chosen before the
coupling, energy, volume, live set or history. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Sweep OAI.Anderson AndersonAC Filter

variable {P : Law} {d m : ℕ} {S g H K C A cP CP cL CL C₀ E : ℝ} (W : Split P (rarity d))

def ChargeBound (d m : ℕ) (C : ℝ) : Prop :=
  ∀ y, S45.neutral y → Data.lattice d m y ≤
    C * S45.power (S45.l1 y) (4/3) * S45.power (S45.l2sq y) (1/3)

theorem charge_bound {e₂ : ℝ} (hd : 3 ≤ d) (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) :
    ∃ (cut : ℕ) (F : ℝ), ∀ C ≥ F, ∀ {g : ℝ} {m : ℕ},
      0 < g → g ≤ 1 → cut ≤ startDepth g → 4*startDepth g ≤ m →
      ∀ E ∈ energyWindow d e₂, ChargeBound d m C := by
  obtain ⟨cut,c,F,_,_,_,hf⟩ := Split.fourier_data he hd
  refine ⟨cut,F,?_⟩
  intro C hC g m hg hs hn hm E hE y hy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := hf g hg hs hn m hm E hE
  exact (h y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) _))
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))

structure Tests (cP CP cL CL C₀ C K H S t₀ : ℝ) : Prop where
  constants : StageBoxes.Constants C cP CP cL CL C₀ K H
  one : 1 ≤ H
  budget : 10*H ≤ S
  guards : StageBoxes.Guards d C W.inputConstant H S t₀
  covers : ∀ {g : ℝ} {m : ℕ}, 0 < g → g ≤ 1 → 1 ≤ startDepth g → Covers d m g H
  install : ∀ {m j : ℕ} {g E : ℝ} (p : Potential (Torus d m)) (old : S78.Endpoint (Torus d m))
      (r : Torus d m → ℂ) (ξ : Torus d m → ℝ),
    0 < m → 0 < g → g ≤ 1 → startDepth g ≤ j → j ≤ m → initial g m ≤ 1 →
    let t := level g j m
    let t' := level g (j+1) m
    t < t₀ → Positioned p E t old r →
    InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ old r →
    (∀ i : old.active, |ξ i| ≤ W.inputConstant * S45.logFactor t^2 * Real.sqrt t) →
    OrdinaryPass p g E H j old r ξ →
    ∃ sw, Positioned (p.advance g j m ξ) E t' sw r ∧ Installed C t t' old sw r

theorem constants (A F : ℝ) (hcP : 0 < cP) (hcL : 0 < cL)
    (hCL : 0 ≤ CL) (hC₀ : 0 < C₀) :
    ∃ C ≥ F, ∃ K : ℝ, ∃ Hmin ≥ (1:ℝ), ∀ H ≥ Hmin, ∃ Smin ≥ 4*A, ∀ S ≥ Smin,
    ∃ t₀ > 0, Tests W cP CP cL CL C₀ C K H S t₀ := by
  let C := max F (max 2 (max CP (max (1/cP) CL)))
  obtain ⟨hF,h₂,hp,hp',hl⟩ : F ≤ C ∧ 2 ≤ C ∧ CP ≤ C ∧ 1/cP ≤ C ∧ CL ≤ C := by
    simpa only [C,max_le_iff] using le_refl C
  have hC : 1 ≤ C := by linarith
  have hc : 1/C ≤ cP := by
    rw [div_le_iff₀ (by linarith : 0 < C)]
    exact (div_le_iff₀' hcP).mp hp'
  let K := max 1 (max (max C₀ CL) (min cL (1/(2*(CP*CP)))/2)⁻¹)
  obtain ⟨hk,hk',hk''⟩ :
      1 ≤ K ∧ max C₀ CL ≤ K ∧ (min cL (1/(2*(CP*CP)))/2)⁻¹ ≤ K :=
    ⟨le_max_left _ _,le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_right _ _)⟩
  obtain ⟨B,hB,hcover⟩ := StageBoxes.exists_of_large d
  obtain ⟨D,_,hguard⟩ := StageBoxes.guards d hC W.inputConstant_ge
  obtain ⟨Z,_,hinst⟩ := installed_of_local d hC W.inputConstant_ge hp hc hcL hCL hC₀
  refine ⟨C,hF,K,max B (max D (max Z (4*(K+C^2)))),hB.trans (le_max_left _ _),?_⟩
  intro H hH
  simp only [max_le_iff] at hH
  obtain ⟨L,hL,hguard'⟩ := hguard H hH.2.1
  obtain ⟨u,hu,hinstall⟩ := hinst H hH.2.2.1
  refine ⟨max (4*A) L,le_max_left _ _,?_⟩
  intro S hS
  have hs := (max_le_iff.mp hS).2
  obtain ⟨v,hv,hg⟩ := hguard' S hs
  refine ⟨min u v,lt_min hu hv,⟨h₂,hcP,hcL,hCL,hC₀,hp,hc,hl,hk',hk'',hk,hH.2.2.2⟩,
    hB.trans hH.1,hL.trans hs,?_,?_,?_⟩
  · intro g j m X _ G V L hm hi h₁ hlt
    exact hg G V L hm hi h₁ (lt_min_iff.mp hlt).2
  · intro g m hg hs hn j hj hm
    exact hcover H hH.1 hg hs hn hj hm
  · intro m j g E p old r ξ hm hg hs hj hj' hi t t' ht
    exact hinstall p old r ξ hm hg hs hj hj' hi (lt_min_iff.mp ht).1

end Anderson.Scheduling.Schedule.Replay
