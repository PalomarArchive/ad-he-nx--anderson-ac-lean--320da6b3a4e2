module

public import General.ConcreteComparisonPrepare

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Reduction of the general-density spectral assertion to the physical
finite jobs on the sampled torus. All numerical limits are fixed before
the coupling and the volume. The preliminary and final scales, all
intermediate reset bounds and the stopping estimates are handled here. -/
noncomputable section
namespace Anderson
open MeasureTheory Scales Scheduling Filter AndersonAC AndersonAC.AgentS45
open OAI.Anderson Split Sweep
open Scheduling.Schedule

/-- Sufficient finite physical construction. The final parameter of
`BranchGoal` specifies the contract for the intervening clearing waves.
The envelope, charge constants, tile budget and terminal threshold are
already available to the construction. -/
def PhysicalBranches (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
  ∀ W : Split P (rarity d), ∀ A p a cP CP cL CL C₀ C H S : ℝ,
  1 ≤ A → 0 < p → 0 < a → 0 < cP → cP ≤ CP → 0 < cL → 0 < CL → 0 < C₀ →
  2 ≤ C → CP ≤ C → 1/C ≤ cP → CL ≤ C → 1 ≤ H → 10*H ≤ S → 4*A ≤ S →
  ∃ (M c B q t₀ : ℝ) (N : ℕ), 1 ≤ M ∧ 0 < c ∧ 1 ≤ B ∧ 0 < q ∧ 0 < t₀ ∧
  ∀ {g : ℝ} {m : ℕ}, 0 < g → g ≤ 1/2 → max 9 (max d N) ≤ startDepth g →
    4*startDepth g ≤ m → initial g m < t₀ → initial g m ≤ Replay.Metric.smallLevel →
    CanRepair W (2*d) g S → Replay.Covers d m g H → Replay.ChargeBound d m C →
  ∀ E ∈ energyWindow d e₂, ∀ (r : ℂ) (T : ∀ i : Block d m g, PreScore i S)
      (U : Anchors d m g), Prepared W A E p a r T →
    Replay.BranchGoal W T U E cP CP cL CL C₀ H q
      (Replay.Clearing W T U E cP CP cL CL C₀ C M c B)

set_option maxHeartbeats 3200000 in
theorem PhysicalBranches.numerical {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (h : PhysicalBranches e₂) : NumericalTrials e₂ := by
  intro d hd P hm hv W
  have hd' : 1 ≤ d := by omega
  have hd'' : 2 ≤ d := by omega
  obtain ⟨A,p,a,cP,CP,cL,CL,C₀,δ,hA,hp,ha,hcP,hcp,hcL,hCL,hC₀,hδ,hstart⟩ :=
    first_seed hd he W
  have hC₀' : 0 < C₀ := lt_of_lt_of_le (by positivity) hC₀
  obtain ⟨cut,F,hcharge⟩ := Replay.charge_bound hd he
  obtain ⟨C,hF,K,H₀,hH₀,hbox⟩ := Replay.constants (CP := 2*CP) W A F (half_pos hcP)
    (half_pos hcL) (show 0 ≤ 2*CL by positivity) hC₀'
  have hC : 1 ≤ C := by
    obtain ⟨_,_,hS⟩ := hbox H₀ le_rfl
    obtain ⟨_,_,hT⟩ := hS _ le_rfl
    exact one_le_two.trans hT.constants.large
  obtain ⟨B₀,_,hdiag⟩ := Replay.diagonal_of_local W hC
  let H := max H₀ B₀
  obtain ⟨S,hS,hS'⟩ := hbox H (le_max_left _ _)
  obtain ⟨u,hu,hkit⟩ := hS' S le_rfl
  have hS₁ : 1 ≤ S := by linarith
  have hc := hkit.constants
  obtain ⟨M,c,B,q,t₀,N,hM,hc',hB,hq,ht₀,hbranch⟩ :=
    h d hd P hm hv W A p a (cP/2) (2*CP) (cL/2) (2*CL) C₀ C H S
      hA hp ha hc.mass (by linarith) hc.lower (by positivity) hC₀'
      hc.large hc.p hc.inv hc.l hkit.one hkit.budget hS
  obtain ⟨L,v,hv',hfinish⟩ := hkit.finish hu hd hcP hcp hcL hCL hC₀ hM hc'
    (zero_le_one.trans hB)
  obtain ⟨w,hw,hrepair⟩ := canRepair W (2*d) hS₁
  obtain ⟨z,hz,hest⟩ := Replay.mixed_estimates (H := S) W hS₁
  let ε := min a (min (eta/4) (min (tagExponent d/4) (q/2)))
  have hη := eta_pos
  have htag : 0 < tagExponent d := div_pos (Split.nu_range hd').1 (by norm_num)
  have heps : 0 < ε := by unfold ε; positivity
  obtain ⟨hea,hee,het,heq⟩ : ε ≤ a ∧ ε ≤ eta/4 ∧ ε ≤ tagExponent d/4 ∧ ε ≤ q/2 := by
    simpa only [ε,le_min_iff] using le_refl ε
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd'
  let n := max (max cut L) (max 9 (max d N))
  let t := min t₀ (min v Replay.Metric.smallLevel)
  have ht : 0 < t := lt_min ht₀ (lt_min hv' Replay.Metric.smallLevel_pos)
  let a₀ := min ((4:ℝ)⁻¹^n) (min (1/2) (min δ (min w (min z (t/2)))))
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  refine ⟨d,tagExponent d,ε,3,a₀,hdR,heps,by linarith,le_rfl,by norm_num,ha₀,?_⟩
  intro g hg hgu
  simp only [a₀,lt_min_iff] at hgu
  obtain ⟨hgn,hgs,hgδ,hgw,hgz,hgt⟩ := hgu
  obtain ⟨⟨hcut,hL⟩,hN⟩ := max_le_iff.mp (depth_growth n hg hgn.le) |>.imp_left max_le_iff.mp
  have hk : d ≤ startDepth g := by omega
  have hs : g ≤ 1 := by linarith
  refine ⟨residualBounds hC,fun E hE => ?_⟩
  filter_upwards [hdiag H (le_max_right _ _) g hg hgs.le,
    eventually_ge_atTop (4*startDepth g)] with m hfinal hvol
  have hvol' : startDepth g ≤ m := by omega
  have hsmall := initial_short ht hg (lt_min (by linarith) hgt) hvol'
  obtain ⟨ht₁,ht₂,ht₃⟩ := (show initial g m < t₀ ∧ initial g m < v ∧
      initial g m < Replay.Metric.smallLevel by simpa only [t,lt_min_iff] using hsmall)
  have hf := hcharge C hF hg hs hcut hvol E hE
  obtain ⟨r,hr⟩ := hstart g hg hgδ m hvol E hE
  obtain ⟨T,hT,hseed⟩ := hr S hS
  obtain ⟨U⟩ := anchors_exist (g := g) (m := m) hd' (by omega) (by omega)
  have hgoal := hbranch hg hgs.le hN hvol ht₁ ht₃.le (hrepair g hg hgw)
    (hkit.covers hg hs (by omega)) hf E hE r T U hT
  obtain ⟨J,R,hjobs,hres⟩ := hfinish T U hg hgs.le hk hL hvol ht₂ hf hseed hgoal
  have hlocal := hest g hg hgz hs (by omega) m T J (tagExponent d) ε q
    (by linarith) hq (by linarith) (hT.rare.smaller hea) hjobs
  have hend := hfinal T U J R E hd'' hk hvol hres
  exact ⟨Tape capacity,inferInstance,ranks capacity,inferInstance,
    ⟨Replay.trial W T U J R hd'' hg hk hvol (le_refl (d:ℝ)) hend hlocal⟩⟩

theorem PhysicalBranches.interval {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (h : PhysicalBranches e₂) : IntervalClaim e₂ :=
  (h.numerical he).interval he.1

theorem PhysicalBranches.tup0035 {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (h : PhysicalBranches e₂) : TUP0035 :=
  (h.numerical he).tup0035 he.1

end Anderson
