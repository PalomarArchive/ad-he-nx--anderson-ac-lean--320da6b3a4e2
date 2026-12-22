module

public import General.Prepared
public import General.Startup
public import General.ConcreteLayout
public import General.ConcreteComparisonStartup
public import General.ConcreteDecay
public import General.ConcreteTrace

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Physical starting sweep for the general density. The deterministic layout uses
the nearest-neighbour gradient. No ordering, potential realization, energy or
volume is used when fixing the constants. The output is stated with a separate
budget C for the score process, which may be enlarged after the other choices.
-/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson MeasureTheory Scales

variable {P : Law} {d : ℕ} {e₂ : ℝ}

set_option maxHeartbeats 2400000 in
/-- The initial scalar fixed point, row, comparison and spatial decay
estimates suffice to run every preliminary tile. -/
theorem deletion_sweep (hd : 3 ≤ d) (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (W : Split P (rarity d)) :
    ∃ (A p a δ : ℝ), 1 ≤ A ∧ 0 < p ∧ 0 < a ∧ 0 < δ ∧
    ∀ g, 0 < g → g < δ → ∀ m : ℕ, 4 * startDepth g ≤ m →
    ∀ E ∈ energyWindow d e₂, ∃ r : ℂ, ∀ C ≥ 4*A,
      ∃ T : ∀ i : Block d m g, PreScore i C, Prepared W A E p a r T := by
  have hd' : 1 ≤ d := by omega
  obtain ⟨p,A₀,hp,hA₀,hpass⟩ :=
    initial_from_fourier W (Split.fourier_data he hd) hd
  obtain ⟨cut,K,hcut,_,hcomp⟩ :=
    uniformComparison_of_resolvent S3.bottomResolvent_proof S3.largeSymbolDecayW_proof hd he
  obtain ⟨K₁,h1,hlay⟩ := Layout.exists_of_large d
  obtain ⟨K₂,_,hentry⟩ := physical_entries d hA₀
  obtain ⟨K₃,_,htrace⟩ := trace_of_far d hA₀ (le_max_left 1 P.R)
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
  let δ := min ((4:ℝ)⁻¹^n) (min 1 (min (t/2) (min (v/2) (min u w))))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨A,p,a,δ,hA,hp,ha,hδ,?_⟩
  intro g hg hs m hm E hE
  simp only [δ,lt_min_iff] at hs
  obtain ⟨hgn,hg1,hgt,hgv,hgu,hgw⟩ := hs
  obtain ⟨hn,hcut'⟩ := max_le_iff.mp (depth_growth n hg hgn.le)
  have hm' : startDepth g ≤ m := by omega
  obtain ⟨L,hL⟩ := hlay H h₁ hg hg1.le (by omega) hm'
  let G := L.cover hH hroom hg hg1.le hm'
  obtain ⟨r,hr⟩ := first g hg hgw m hm E hE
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
      tr hd' hg hg1.le hn hm T ω D hsmall' hinit (hω hD) hfar G rfl,
      rows hd' hg hg1.le hn hm hbudget T ω D hsmall hinit hfar⟩
  have hready : ReadyToContinue W T E r p :=
    ready_to_continue W G T hmat (spatial W G T hd' hH hg hgu hm hsp)
  have hT : Prepared W A E p a r T := ⟨had,htrack,hrare,hready⟩
  exact ⟨r,fun C hbound => ⟨_,hT.enlarge (by linarith) hbound⟩⟩

end Anderson.Scheduling
