module

public import General.UniformTests
public import General.UniformBranch
public import General.UniformSeed
public import General.UniformJobs

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The constants for all three kinds of trial are fixed before the choice of
the law, given a common support radius and a bound for the martingale steps.
A single reference split V supplies the ordinary matrix tests. Only its
input constant is used, and the same tests apply to every other split by
Tests.changeLaw. No comparison of probabilities between laws is used.
-/
noncomputable section
namespace Anderson
open MeasureTheory Scales Scheduling Filter AndersonAC AndersonAC.AgentS45
open OAI.Anderson Split Sweep
open Scheduling.Schedule

set_option maxHeartbeats 4200000 in
theorem uniform_numerical {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (d : ℕ) (hd : 3 ≤ d) (R D : ℝ) (hR : 0 < R) (hD : 0 < D)
    {P₀ : Law} (V : Split P₀ (rarity d)) (hV : V.C = D) (hVτ : V.τ.R = R) :
    ∃ c t : ℝ, 0 < c ∧ 4*c ≤ tagExponent d ∧ 0 < t ∧
    ∀ {P : Law} (W : Split P (rarity d)), P.R = R → W.τ.R = R → W.C = D →
    ∀ g : ℝ, 0 < g → g < t → ∃ b : S9.CertificateBounds,
      ∀ E ∈ energyWindow d e₂, ∀ᶠ m : ℕ in atTop,
        ∃ (α : Type) (_ : MeasurableSpace α) (Q : Measure α), IsProbabilityMeasure Q ∧
          Nonempty (W.TrialPlan Q g E b d (tagExponent d) c 3 m) := by
  have hd' : 1 ≤ d := by omega
  have hd'' : 2 ≤ d := by omega
  obtain ⟨A,p,a,cP,CP,cL,CL,C₀,δ,hA,hp,ha,hcP,hcp,hcL,hCL,hC₀,hδ,hstart⟩ :=
    uniform_first_seed hd he R D hR hD
  have hC₀' : 0 < C₀ := lt_of_lt_of_le (by positivity) hC₀
  obtain ⟨cut,F,hcharge⟩ := Replay.charge_bound hd he
  obtain ⟨C,hF,K,H₀,hH₀,hbox⟩ := Replay.constants (CP := 2*CP) V A F (half_pos hcP)
    (half_pos hcL) (show 0 ≤ 2*CL by positivity) hC₀'
  have hC : 1 ≤ C := by
    obtain ⟨_,_,hS⟩ := hbox H₀ le_rfl
    obtain ⟨_,_,hT⟩ := hS _ le_rfl
    exact one_le_two.trans hT.constants.large
  obtain ⟨B₀,_,hdiag⟩ := Replay.uniform_diagonal d V.inputConstant_ge hC
  let H := max H₀ B₀
  obtain ⟨S,hS,hS'⟩ := hbox H (le_max_left _ _)
  obtain ⟨u,hu,hkit⟩ := hS' S le_rfl
  have hS₁ : 1 ≤ S := by linarith
  have hc := hkit.constants
  obtain ⟨M,c,B,q,t₀,N,hM,hc',hB,hq,ht₀,hbranch⟩ :=
    uniform_physical (e₂ := e₂) d hd R D hR hD A p a (cP/2) (2*CP) (cL/2) (2*CL) C₀ C H S
      hA hp ha hc.mass (by linarith) hc.lower (by positivity) hC₀'
      hc.large hc.p hc.inv hc.l hkit.one hkit.budget hS
  obtain ⟨L,v,hv',hfinish⟩ := hkit.finish_uniform hu hd hcP hcp hcL hCL hC₀ hM hc'
    (zero_le_one.trans hB)
  obtain ⟨w,hw,hrepair⟩ := uniform_canRepair (d := d) R D hR hD (2*d) hS₁
  obtain ⟨z,hz,hest⟩ := Replay.uniform_mixed_estimates (d := d) (H := S) R D hR hD hS₁
  let ε := min a (min (eta/4) (min (tagExponent d/4) (q/2)))
  have hη := eta_pos
  have htag : 0 < tagExponent d := div_pos (Split.nu_range hd').1 (by norm_num)
  have heps : 0 < ε := by unfold ε; positivity
  obtain ⟨hea,hee,het,heq⟩ : ε ≤ a ∧ ε ≤ eta/4 ∧ ε ≤ tagExponent d/4 ∧ ε ≤ q/2 := by
    simpa only [ε,le_min_iff] using le_refl ε
  let n := max (max cut L) (max 9 (max d N))
  let t := min t₀ (min v Replay.Metric.smallLevel)
  have ht : 0 < t := lt_min ht₀ (lt_min hv' Replay.Metric.smallLevel_pos)
  let a₀ := min ((4:ℝ)⁻¹^n) (min (1/2) (min δ (min w (min z (t/2)))))
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  refine ⟨ε,a₀,heps,by linarith,ha₀,?_⟩
  intro P W hP hτ hD' g hg hgu
  have heq : W.inputConstant = V.inputConstant := by
    simp only [Split.inputConstant, hD', hτ, hV, hVτ]
  simp only [a₀,lt_min_iff] at hgu
  obtain ⟨hgn,hgs,hgδ,hgw,hgz,hgt⟩ := hgu
  obtain ⟨⟨hcut,hL⟩,hN⟩ := max_le_iff.mp (depth_growth n hg hgn.le) |>.imp_left max_le_iff.mp
  have hk : d ≤ startDepth g := by omega
  have hs : g ≤ 1 := by linarith
  refine ⟨residualBounds hC,fun E hE => ?_⟩
  filter_upwards [hdiag H (le_max_right _ _) W heq g hg hgs.le,
    eventually_ge_atTop (4*startDepth g)] with m hfinal hvol
  have hvol' : startDepth g ≤ m := by omega
  have hsmall := initial_short ht hg (lt_min (by linarith) hgt) hvol'
  obtain ⟨ht₁,ht₂,ht₃⟩ := (show initial g m < t₀ ∧ initial g m < v ∧
      initial g m < Replay.Metric.smallLevel by simpa only [t,lt_min_iff] using hsmall)
  have hf := hcharge C hF hg hs hcut hvol E hE
  obtain ⟨r,hr⟩ := hstart W hP hτ hD' g hg hgδ m hvol E hE
  obtain ⟨T,hT,hseed⟩ := hr S hS
  obtain ⟨U⟩ := anchors_exist (g := g) (m := m) hd' (by omega) (by omega)
  have hgoal := hbranch W hP hτ hD' hg hgs.le hN hvol ht₁ ht₃.le (hrepair W hP hτ hD' g hg hgw)
    (hkit.covers hg hs (by omega)) hf E hE r T U hT
  obtain ⟨J,R,hjobs,hres⟩ := hfinish W heq T U hg hgs.le hk hL hvol ht₂ hf hseed hgoal
  have hlocal := hest W hP hτ hD' g hg hgz hs (by omega) m T J (tagExponent d) ε q
    (by linarith) hq (by linarith) (hT.rare.smaller hea) hjobs
  have hend := hfinal T U J R E hd'' hk hvol hres
  exact ⟨Tape capacity,inferInstance,ranks capacity,inferInstance,
    ⟨Replay.trial W T U J R hd'' hg hk hvol (le_refl (d:ℝ)) hend hlocal⟩⟩

end Anderson
