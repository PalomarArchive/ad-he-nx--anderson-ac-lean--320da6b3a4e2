module

public import General.UniformNumerical
public import General.UniformRestore
public import General.UniformSplit

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The depth needed for the history estimate is chosen from the common
failure exponent. This gives one coupling threshold before the site law
is selected. The volume cutoff may still depend on the law and energy. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Filter Topology AndersonAC
open Split

/-- Uniform finite-volume estimate from a common martingale bound. -/
theorem uniform_five {e₂ : ℝ} (he : e₂ ∈ Ioo (0:ℝ) (1/100)) :
    UniformFive e₂ := by
  intro d hd R B hR hB
  have hd' : 1 ≤ d := by omega
  obtain ⟨hp,hp'⟩ := rarity_range hd'
  obtain ⟨D,hD,hs⟩ := uniform_split R B (rarity d) hR hB hp hp'
  by_cases hex : ∃ P : Law, P.R = R ∧ P.B ≤ B ∧ P.mean = 0 ∧ P.variance = 1
  case neg =>
    exact ⟨1,one_pos,fun P hP hb hm hv => (hex ⟨P,hP,hb,hm,hv⟩).elim⟩
  obtain ⟨P₀,h₀,h₁,h₂,h₃⟩ := hex
  obtain ⟨V,hV,hVτ⟩ := hs P₀ h₀.le h₁ h₂ h₃
  obtain ⟨c,t,hc,hca,ht,hsmall⟩ := uniform_numerical he d hd R D hR hD V hV (hVτ.trans h₀)
  obtain ⟨u,hu,hready⟩ := uniform_ready hd'
  obtain ⟨M,hM⟩ := eventually_atTop.1 (birthBudget hc hca)
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd'
  obtain ⟨N,hN⟩ := History.success_bound d hd d c 3 hdR hc (by norm_num)
  refine ⟨min (min t u) ((4:ℝ)⁻¹ ^ (max M N)),lt_min (lt_min ht hu) (by positivity),?_⟩
  intro P hP hb hm hv g hg hg'
  obtain ⟨W,hW,hτ⟩ := hs P hP.le hb hm hv
  obtain ⟨⟨hgt,hgu⟩,hgn⟩ := (show (g < t ∧ g < u) ∧ g < (4:ℝ)⁻¹ ^ (max M N) from by
    simpa only [lt_min_iff] using hg')
  have hn := depth_growth _ hg hgn.le
  obtain ⟨b,hb'⟩ := hsmall W hP (hτ.trans hP) hW g hg hgt
  refine ⟨b,fun E hE => ?_⟩
  have hlim : Tendsto (fun m : ℕ => 1 - Real.exp (-(m : ℝ))) atTop (𝓝 1) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hb' E hE,eventually_ge_atTop (4*startDepth g)] with m hx hm'
    obtain ⟨α,mα,Q,hQ,⟨T⟩⟩ := hx
    let _ : MeasurableSpace α := mα
    let _ : IsProbabilityMeasure Q := hQ
    have hr := T.run hg (hready W g hg hgu) hm' le_rfl (hM _ ((le_max_left _ _).trans hn))
    exact hN P m (startDepth g) g E b (Experiment α (S78.Torus d m))
      ((le_max_right _ _).trans hn) hm' hr
  · let _ : OAI.Anderson.SiteLaw := P.boxed
    exact Eventually.of_forall fun m => by unfold certificateProbability; exact measureReal_le_one

end Anderson
