module

public import General.EveryTrial

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The conditional estimate for a clearing trial quantifies over all
probability measures on the sample space. The site law enters this
estimate only through the bound on the scalar increments. This allows
the threshold for assembling the physical branches to be chosen before
the site law.
-/
noncomputable section
namespace Anderson
open MeasureTheory Scales Scheduling AndersonAC Split Sweep
open Scheduling.Schedule Scheduling.Schedule.Replay Scheduling.CT

/-- All splits with the given increment constant use the same heat
threshold. The representative in the proof supplies only the number
entering the deterministic upper bound in the local input. -/
theorem uniform_heat_tails {d : ℕ} (hd : 3 ≤ d) (D : ℝ)
    {c K : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hCK : c ≤ K) :
    ∃ t₀ > 0, ∀ {P : Law} (W : Split P (rarity d)), W.C = D →
      ∀ m : ℕ, ∀ t, t ≤ t₀ → HeatTail W m c K heatLag (S6.clearingExponent d) t := by
  by_cases h : ∃ (P : Law) (W : Split P (rarity d)), W.C = D
  · obtain ⟨P₀,W₀,h₀⟩ := h
    obtain ⟨u,hu,htail⟩ := heat_tails W₀ hd hc hK hCK heatLag_tendsto
    refine ⟨u,hu,?_⟩
    intro P W hW m t ht
    unfold HeatTail
    rw [hW, ← h₀]
    exact htail m t ht
  · exact ⟨1,one_pos,fun {P} W hW => (h ⟨P,W,hW⟩).elim⟩

set_option maxHeartbeats 2600000 in
/-- Choose the clearing bounds uniformly for the split laws used in
Corollary 6. Only the common scalar bound is needed here. -/
theorem uniform_physical {e₂ : ℝ} (d : ℕ) (hd : 3 ≤ d) (R D : ℝ)
    (_hR : 0 < R) (_hD : 0 < D) :
  ∀ A p a cP CP cL CL C₀ C H S : ℝ,
  1 ≤ A → 0 < p → 0 < a → 0 < cP → cP ≤ CP → 0 < cL → 0 < CL → 0 < C₀ →
  2 ≤ C → CP ≤ C → 1/C ≤ cP → CL ≤ C → 1 ≤ H → 10*H ≤ S → 4*A ≤ S →
  ∃ (M c B q t₀ : ℝ) (N : ℕ), 1 ≤ M ∧ 0 < c ∧ 1 ≤ B ∧ 0 < q ∧ 0 < t₀ ∧
  ∀ {P : Law} (W : Split P (rarity d)), P.R = R → W.τ.R = R → W.C = D →
  ∀ {g : ℝ} {m : ℕ}, 0 < g → g ≤ 1/2 → max 9 (max d N) ≤ startDepth g →
    4*startDepth g ≤ m → initial g m < t₀ → initial g m ≤ Replay.Metric.smallLevel →
    CanRepair W (2*d) g S → Replay.Covers d m g H → Replay.ChargeBound d m C →
  ∀ E ∈ OAI.Anderson.energyWindow d e₂, ∀ (r : ℂ) (T : ∀ i : Block d m g, PreScore i S)
      (U : Anchors d m g), Prepared W A E p a r T →
    Replay.BranchGoal W T U E cP CP cL CL C₀ H q
      (Replay.Clearing W T U E cP CP cL CL C₀ C M c B) := by
  intro A p a cP CP cL CL C₀ C H S _ _ _ hcP hcp hcL hCL hC₀ hC hCP hPC _ _ hS _
  obtain ⟨M,c,B,w,L,hM,hc,hB,hw,hadmit⟩ :=
    Replay.accepts d hd hcP hcL hCL hC₀ hC hCP hPC
  have hle := hcp.trans hCP
  have hpiv := pivotScale_pos d hcP hle
  obtain ⟨u,hu,htail⟩ := uniform_heat_tails hd D hcP (one_le_two.trans hC) hle
  refine ⟨M,c,B,S6.clearingExponent d,min w (min u (pivotScale d cP C)),L,hM,hc,hB,
    AgentS6.clearingExponent_pos d hd,lt_min hw (lt_min hu hpiv),?_⟩
  intro P W _ _ hW g m hg hs hn hm ht hl hr hcover _ E _ r T U _
  obtain ⟨hw',hu',ht'⟩ := (show initial g m < w ∧ initial g m < u ∧
    initial g m < pivotScale d cP C by simpa only [lt_min_iff] using ht)
  let params : Parameters W T U := ⟨E,cP,CP,cL,CL,C₀,C,H,cP,C,heatLag,by omega,hg,hs,
    by omega,hm,by linarith,hPC,hS,hcover,hr⟩
  have he : Eligible params := ⟨rfl,rfl,rfl,hcP,hCP,by omega,hl,ht'⟩
  obtain ⟨J,Q,replacement,hmix,hfinal,hordinary,hlinks⟩ :=
    params.tickets (fun j hj hjm =>
      params.clear_of_next hcP hCP (every_trial params he j hj hjm))
  refine ⟨J,trialRecord Q replacement,?_,hfinal,hordinary,?_⟩
  · exact mixed_of_clearing hmix (by omega) hg hs (by omega) hm hl hcP ht'
      (htail W hW m _ hu'.le)
  · exact hadmit W T U J _ (by omega) hg (by linarith) (by omega) hm
      (by omega) hw' hl (trialRecord_count Q replacement J) hlinks

end Anderson
