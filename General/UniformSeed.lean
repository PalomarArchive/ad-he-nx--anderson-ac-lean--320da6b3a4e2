module

public import General.UniformSeedBase
public import General.ConcreteComparisonFirst

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
For the first sweep we fix the radius and scalar increment bound before
choosing the site law. They enter only in the spatial estimate for the
trace and the local probability bound. All deterministic estimates and
the reset are the same as in the fixed-law argument.
-/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson MeasureTheory Scales Filter
open AndersonAC.S45 AndersonAC.AgentS45 AndersonAC.Monitor
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {d : ℕ} {e₂ : ℝ}

section
open AndersonAC.S78
private theorem uniform_preliminary {C Y : ℝ} (hY : 1 ≤ Y) (hd : 1 ≤ d) (hC : 1 ≤ C) :
    ∃ c > 0, ∃ g₀ > 0, ∀ {P : Law} (W : Split P (rarity d)), W.inputConstant = Y →
    ∀ g, 0 < g → g < g₀ →
    ∀ m : ℕ, 4*startDepth g ≤ m →
    ∀ (j : Block d m g) (T : PreScore j C), T.Admissible →
    ∀ A, MeasurableSet[blocks d m g (number j)] A →
    (W.random (ranks capacity) _).real (A ∩ T.rejected) ≤
      (W.random (ranks capacity) _).real A * birthBound c (startDepth g+1) := by
  obtain ⟨Z,hZ,u,hu,H⟩ := uniform_physical_monitor_cover hC hY
  obtain ⟨v,hv,G⟩ := Split.raw_cover_bound (2*d) 16 (hC.trans hZ)
  obtain ⟨w,hw,R⟩ := uniform_ready hd
  let a := min (tagExponent d) (eta/4)
  have he := eta_pos
  have ha : 0 < a := lt_min (div_pos (nu_range hd).1 (by norm_num)) (by positivity)
  have ha' : 4*a ≤ eta := by linarith [show a ≤ eta/4 from min_le_right _ _]
  have hc : 0 < a/4 := by positivity
  obtain ⟨n,hn⟩ := eventually_atTop.1 (birthBudget (a := a) hc (by linarith))
  refine ⟨a/4,hc,min (min u v) (min w ((4:ℝ)⁻¹^(n+1))),
    lt_min (lt_min hu hv) (lt_min hw (by positivity)),?_⟩
  intro P W hW g hg hg' m hm j T hT A hA
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hg'
  obtain ⟨hgu,hgv⟩ := lt_min_iff.mp h₁
  obtain ⟨hgw,hgn⟩ := lt_min_iff.mp h₂
  have hsmall : g ≤ 1 := hgn.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hdg := depth_growth (n+1) hg hgn.le
  have hmeas : MeasurableSet A := (blocks d m g).le _ _ hA
  apply W.preSlot_bound (ranks capacity) (R W g hg hgw) hm (block_nonempty j) hmeas
    (unseen_before j hA) (N := T.crossing) (Set.Subset.refl _)
    (show a ≤ tagExponent d from min_le_left _ _) (hn _ (by omega))
  apply G g hg hgv (startDepth g) m (startDepth g) le_rfl (by omega) (Nat.le_succ _) a ha' P _ W _ (ranks capacity)
    _ A T.crossing hmeas
  intro hp
  exact H W hW g hg hgu (startDepth g) m le_rfl (by omega) _ (ranks capacity) _ A T.crossing _
    hmeas hp (T.monitored hT W hC hg hsmall (by omega) hm hA hp)

end

private theorem uniform_initial_from_fourier {Y : ℝ} (hY : 1 ≤ Y)
    {e₂ : ℝ} (h : Split.FourierData d e₂) (hd : 3 ≤ d) :
    ∃ p A₀ : ℝ, 0 < p ∧ 1 ≤ A₀ ∧ ∀ A ≥ A₀, ∀ H ≥ (1:ℝ), ∀ c > (0:ℝ),
    ∃ a > 0, ∃ δ > 0, ∀ {P : Law} (W : Split P (rarity d)), W.inputConstant = Y →
    ∀ g, 0 < g → g < δ →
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
  obtain ⟨a,ha'',v,hv,hrare⟩ := uniform_preliminary hY (show 1 ≤ d by omega) ha'
  refine ⟨a,ha'',min u (min v (min ((4:ℝ)⁻¹^2) (min 1 (w/2)))),
    lt_min hu (lt_min hv (lt_min (by norm_num) (lt_min zero_lt_one (by positivity)))),?_⟩
  intro P W hW g hg hs m hm E hE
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
    exact hrare W hW g hg h₃ m hm j (T j)
      (pass_admissible G E r hm' (zero_le_one.trans ha') j) U hU
  · filter_upwards [hr W] with ω hω
    obtain ⟨D,hB,hr',ht,hv,hp',hinit,_⟩ := hω
    have hi := hinit.enlarge hA₀ hA
    have ht' : D.t < w := by rw [ht]; exact initial_short hw hg h₆ hm'
    refine ⟨D,hB,hr',ht,hv,hp',hinit,hi,?_⟩
    exact hpass G ω D hg (lt_min_iff.mp h₆).1.le hn hm ht'
      (matches_all T E r ω D W hm' hB hv hr' ht) hi

set_option maxHeartbeats 3500000 in
theorem uniform_first_seed (hd : 3 ≤ d) (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (R D : ℝ) (_hR : 0 < R) (_hD : 0 < D) :
    ∃ (A p a cP CP cL CL C₀ δ : ℝ), 1 ≤ A ∧ 0 < p ∧ 0 < a ∧
    0 < cP ∧ cP ≤ CP ∧ 0 < cL ∧ 0 < CL ∧ 4/cP^2+1 ≤ C₀ ∧ 0 < δ ∧
    ∀ {P : Law} (W : Split P (rarity d)), P.R = R → W.τ.R = R → W.C = D →
    ∀ g, 0 < g → g < δ → ∀ m : ℕ, 4 * startDepth g ≤ m →
    ∀ E ∈ energyWindow d e₂, ∃ r : ℂ, ∀ C ≥ 4*A,
      ∃ T : ∀ i : Block d m g, PreScore i C, Prepared W A E p a r T ∧
        ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
          Seed E g cP CP cL CL C₀ (firstState T ω) := by
  let Y := max (4*D) (2 * max 1 R)
  have hY : 1 ≤ Y := by
    exact le_trans (by linarith [le_max_left (1:ℝ) R]) (le_max_right _ _)
  have hd' : 1 ≤ d := by omega
  obtain ⟨p,A₀,hp,hA₀,hpass⟩ :=
    uniform_initial_from_fourier hY (Split.fourier_data he hd) hd
  obtain ⟨cut,K,hcut,_,hcomp⟩ :=
    uniformComparison_of_resolvent S3.bottomResolvent_proof S3.largeSymbolDecayW_proof hd he
  obtain ⟨K₁,h1,hlay⟩ := Layout.exists_of_large d
  obtain ⟨K₂,_,hentry⟩ := physical_entries d hA₀
  obtain ⟨K₃,_,htrace⟩ := trace_of_far d hA₀ (le_max_left 1 R)
  obtain ⟨K₄,_,hrow⟩ := rows_of_far d hA₀
  obtain ⟨K₅,_,hshell⟩ := physical_shell d
  let H := max K (max K₁ (max K₂ (max K₃ (max K₄ K₅))))
  obtain ⟨h0,h₁,h₂,h₃,h₄,h₅⟩ :
      K ≤ H ∧ K₁ ≤ H ∧ K₂ ≤ H ∧ K₃ ≤ H ∧ K₄ ≤ H ∧ K₅ ≤ H := by
    simpa only [H,max_le_iff] using (le_refl H)
  have hH := h1.trans h₁
  obtain ⟨c,hc,v,hv,tr⟩ := htrace H h₃
  obtain ⟨B,hB,t,ht,rows⟩ := hrow H h₄
  obtain ⟨A₁,hA₁,hcap⟩ := choose_capacity d H A₀
  let A := max A₁ B
  have hlarge : A₁ ≤ A := le_max_left _ _
  have hA := hA₀.trans (hA₁.trans hlarge)
  have hbudget : B ≤ 4*A := by linarith [show B ≤ A from le_max_right _ _]
  obtain ⟨hk,hh,hroom⟩ := hcap A hlarge
  obtain ⟨a,ha,w,hw,first⟩ := hpass A (hA₁.trans hlarge) H hH c hc
  obtain ⟨u,hu,spatial⟩ := spatial_from_rows hA₀
  let n := max 2 cut
  obtain ⟨cP,CP,cL,CL,C₀,s,hcP,hcp,hcL,hCL,hC₀,hs,hreset⟩ :=
    initialBounds_of_resolvent S3.bottomResolvent_proof S3.largeSymbolDecayW_proof hd he hA (4*A)
  let δ := min ((4:ℝ)⁻¹^n) (min 1 (min (t/2) (min (v/2) (min u w))))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨A,p,a,cP,CP,cL,CL,C₀,min δ s,hA,hp,ha,hcP,hcp,hcL,hCL,hC₀,lt_min hδ hs,?_⟩
  intro P W hR hτ hD g hg hgs m hm E hE
  have hW : W.inputConstant = Y := by rw [inputConstant,hτ,hD]
  obtain ⟨hs,hresetSmall⟩ := lt_min_iff.mp hgs
  simp only [δ,lt_min_iff] at hs
  obtain ⟨hgn,hg1,hgt,hgv,hgu,hgw⟩ := hs
  obtain ⟨hn,hcut'⟩ := max_le_iff.mp (depth_growth n hg hgn.le)
  have hm' : startDepth g ≤ m := by omega
  obtain ⟨L,hL⟩ := hlay H h₁ hg hg1.le (by omega) hm'
  let G := L.cover hH hroom hg hg1.le hm'
  obtain ⟨r,hr⟩ := first W hW g hg hgw m hm E hE
  obtain ⟨hC,had,htrack,hrare,hmat⟩ := hr G
  let T := passScores G E r hm' hC
  have hsp : SpatialRows W G T E r p c A₀ := by
    refine ⟨hk,hh,L.canonical hH hroom hg hg1.le hm',hshell H h₅ m,?_⟩
    filter_upwards [physical_scalars (m := m) W hg] with ω hω
    intro D hD
    have hfar := hentry H h₂ hd' hg hg1.le hn hm W T E r p ω D hD
    have hinit := hD.2.2.2.2.2
    have hsmall : D.t < t := by
      rw [hD.2.2.1]
      exact initial_short ht hg (lt_min hg1 hgt) hm'
    have hsmall' : D.t < v := by
      rw [hD.2.2.1]
      exact initial_short hv hg (lt_min hg1 hgv) hm'
    obtain ⟨_,him,hinv,hfix,_⟩ := hD.reference
    have hpos : 0 < r.im := (one_div_pos.mpr (zero_lt_one.trans_le hA₀)).trans_le him
    refine ⟨(hD.comparison G).mpr (hcomp h0 hg hg1.le hcut' hm hE hpos hinv hfix G hL),
      tr hd' hg hg1.le hn hm T ω D hsmall' hinit (by rw [← hR]; exact hω hD) hfar G rfl,
      rows hd' hg hg1.le hn hm hbudget T ω D hsmall hinit hfar⟩
  have hready : ReadyToContinue W T E r p :=
    ready_to_continue W G T hmat (spatial W G T hd' hH hg hgu hm hsp)
  have hT : Prepared W A E p a r T := ⟨had,htrack,hrare,hready⟩
  refine ⟨r,fun C hbound => ⟨_,hT.enlarge (by linarith) hbound,?_⟩⟩
  filter_upwards [hT.matrix] with ω hw
  obtain ⟨D,hD,ho⟩ := hw
  exact hreset hg hresetSmall hm E hE W r p T ω D hD ho

end Anderson.Scheduling
