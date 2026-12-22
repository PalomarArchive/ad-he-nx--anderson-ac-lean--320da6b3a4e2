module

public import General.ConcreteDecayAssemblyCore
public import General.ConcreteContinuationHeat

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Uniform assembly for any prefix of a physical replay. The successful
inspection data in this prefix are the only trial inputs needed. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT Sweep
open scoped Classical

private theorem enlarge {I : Type} [Fintype I] {M : Matrix I I ℂ} {B C t : ℝ}
    (h : HeatChange.Bounds B t M) (hBC : B ≤ C) (ht : 0 < t) :
    HeatChange.Bounds C t M := by
  refine ⟨fun i j => (h.1 i j).trans ?_,fun i => (h.2.1 i).trans ?_,h.2.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBC (Real.sqrt_nonneg _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right hBC (by positivity)
  · exact mul_le_mul_of_nonneg_right hBC (by positivity)

set_option maxHeartbeats 1500000 in
theorem assembly (d : ℕ) (hd : 3 ≤ d) {cP : ℝ} (hcP : 0 < cP) :
    ∃ C₀ ≥ (512:ℝ), ∃ N : ℕ, ∀ {L : Law} {m : ℕ} {g H E C c P : ℝ}
    (W : Split L (rarity d)) (T : ∀ b : Block d m g, PreScore b H)
    (V : Anchors d m g) (J : Journal d m) (R : Record d m) (ω : Sample d m)
    (j : ℕ) (sw : Endpoint (Torus d m)) (r : Torus d m → ℂ) (b : ℝ)
    (hd' : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g) (hm : 4*startDepth g ≤ m)
    (hj : startDepth g ≤ j) (hjm : j < m),
    let X := route W T V J R ω hd' hg hk hm hj hjm
    ∀ n : Fin (X.lane.length + 1),
    C₀ ≤ C → 0 < c → c ≤ cP → c ≤ SolS6.localizationRate d cP / 4 → 4/(3*cP) ≤ C →
    1 ≤ P → g ≤ 1 → N ≤ startDepth g → initial g m ≤ smallLevel →
    initial g m ≤ (cP/4)^2 → CountBound J R g ω → (∀ i, cP ≤ (r i).im ∧ ‖r i‖ ≤ C) →
    0 < b → b ≤ level g (j+1) m → Positioned X.incoming E (level g (j+1) m) sw r →
    Admission sw r (level g (j+1) m) b C c → S9.allPrincipalInvertible (W.physical d m g ω) E →
    (∀ a : Fin X.lane.length, a.castSucc < n →
      Linked ω (X.phase a.castSucc) (X.phase a.succ) (level g (j+1) m) r
        (X.state E (level g (j+1) m) r sw a.castSucc)) →
    ∃ I : AssemblyInput d m n.val (level g (j+1) m) b r,
      I.C = C ∧ I.c = c ∧ I.P = P ∧ I.state 0 = sw ∧
      I.state (Fin.last n.val) = X.state E (level g (j+1) m) r sw n := by
  obtain ⟨C₀,hC₀,N,hhalo⟩ := Lane.halo_uniform d hd
  obtain ⟨B,_,hheat⟩ := HeatChange.of_done hcP
  refine ⟨max C₀ B,hC₀.trans (le_max_left _ _),N,?_⟩
  intro L m g H E C c P W T V J R ω j sw r b hd' hg hk hm hj hjm X n
    hC hc hcc hcr hC' hP hs hN h hts hbnd hr hb hbt hw ha hinv hlinked
  have ht := level_pos hg (j+1) m
  have hle := level_le_start hg (show startDepth g ≤ j+1 by omega) m
  have ht1 := hle.trans (h.trans smallLevel_le_one)
  have he : level g (j+1) m = stageScale (factor g) X.lane.j m :=
    level_formula (show startDepth g ≤ j+1 by omega) m
  have hu : factor g ∈ Set.Ioc (1/4:ℝ) 1 := factor_range hg hs
  obtain ⟨hC,hB⟩ := max_le_iff.mp hC
  refine X.assemble n (by omega) (by omega) hu hjm he hcP (hC₀.trans hC) hc hcc hcr hC'
    hP ht ht1 (hle.trans hts) hb hbt hr hw ha hinv
    (lane_half W T V J R ω hd' hg hk hm hj hjm hs)
    (lane_metric W T V J R ω hd' hg hk hm hj hjm hs h hbnd)
    (hbnd (j+1) (by omega) hjm)
    (hhalo X.lane hC hu hjm he ht ht1 (show N ≤ j+1 by omega)) ?_
  intro a hap
  obtain ⟨U,F,v,G,order,q,hq⟩ := hlinked a hap
  have hlow : ∀ i, cP ≤ (r i).im := fun i => (hr i).1
  have hp := X.positioned hw ht hcP hlow
  exact enlarge (hheat (hp a.castSucc) (hp a.succ) (X.terminal_unit hinv _)
    (X.terminal_unit hinv _) ht ht1 (by omega) hlow hq) hB ht

end Anderson.Scheduling.Schedule.Replay.Metric
