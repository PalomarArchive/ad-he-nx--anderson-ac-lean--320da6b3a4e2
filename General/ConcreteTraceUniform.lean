module

public import General.ConcreteTraceHistory
public import General.ConcreteTracePrefix

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Uniform comparison through all ordinary sweeps, clearing waves and
diagonal resets, from an initially thinned history. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open Sweep AndersonAC S78 AgentS78 Recenter MeasureTheory Scales Split

set_option maxHeartbeats 1500000 in
theorem final_position (d : ℕ) (hd : 3 ≤ d) {cP CP cL CL C₀ C c P : ℝ}
    (hcP : 0 < cP) (hCP : cP ≤ CP) (hcL : 0 < cL) (hCL : 0 < CL)
    (hC₀ : 4/cP^2 + 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c) (hP : 0 ≤ P) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ {A : Law} {m : ℕ} {K g : ℝ} (W : Split A (rarity d))
      (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
      (J : Journal d m) (R : Record d m) (E : ℝ),
      0 < g → g ≤ 1 → N ≤ startDepth g → 4 * startDepth g ≤ m → initial g m < t₀ →
      Preparation W T U J R E cP CP cL CL C₀ C c P →
      FinalPosition W T U J R E (cP/2) (2*CP) (cL/2) (2*CL) C₀ := by
  obtain ⟨L,hL,t₁,ht₁,hadv⟩ := Recenter.advance d hd hC hc hP
  obtain ⟨N,huni⟩ := DeletionInduction.prefix_after_deletion d hd cP CP cL CL (8*L+4)
    hcP hCP hcL hCL (by linarith) C₀ hC₀
  have hL₀ : 0 < L := by linarith
  obtain ⟨t₂,ht₂,hsmall⟩ := SolS78.reset_radius_small (0.10*S78.delta) ((1/4)/L)
    (by norm_num [S78.delta]) (by positivity)
  refine ⟨max N 1,min t₁ t₂,lt_min ht₁ ht₂,?_⟩
  intro A m K g W T U J R E hg hg' hn hm ht h
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  obtain ⟨ht',ht''⟩ := lt_min_iff.mp ht
  have hu : factor g ∈ Set.Ioc (1/4:ℝ) 1 := factor_range hg hg'
  let n₀ := startDepth g
  let t := fun j => stageScale (factor g) j m
  have htj (j) (hj : n₀ ≤ j) : t j = level g j m := (level_formula hj m).symm
  have hinit : t n₀ = initial g m := (htj _ le_rfl).trans (level_start g m)
  have he : L * t n₀ ^ (0.10*S78.delta) ≤ 1/4 :=
    (le_div_iff₀' hL₀).mp (hsmall _ (stageScale_pos' hu _ _) (hinit.trans_lt ht''))
  filter_upwards [h] with ω hw
  intro hpen hgood
  obtain ⟨hseed,hrise⟩ := hw hpen hgood
  let p := fun j => states W T U J R j ω
  obtain ⟨s,r,ha,hM,hdamp,hb,hk⟩ := hseed
  rw [← hinit] at hdamp hk
  have hpos : Positioned (p n₀) E (t n₀) s r := ⟨ha,hM,hdamp⟩
  have hbound {j : ℕ} {S : ℕ → Endpoint (Torus d m)} {Z : ℕ → Torus d m → ℂ}
      (hj : n₀ ≤ j) (hjm : j ≤ m)
      (hh : History p E cP CP cL CL C₀ L (factor g) n₀ j S Z) :
      InitialBounds d m n₀ j (factor g) (cP/2) (2*CP) (cL/2) (2*CL) C₀ (S j) (Z j) := by
    rcases Nat.eq_or_lt_of_le hj with hj|hj
    · subst j
      exact initial_weaken hcP hCP hcL hCL (stageScale_pos' hu _ _).le hh.1
    let H := hh.toPrefix hu hL hn₁ hjm he
    exact initial_of_stage (stageScale_pos' hu _ _).le
      (huni m n₀ j (factor g) H hn₀ hm hjm hu hh.1 hh.2.1 j hj le_rfl)
  have hall (j : ℕ) (hj : n₀ ≤ j) (hjm : j ≤ m) :
      ∃ S Z, History p E cP CP cL CL C₀ L (factor g) n₀ j S Z := by
    induction j,hj using Nat.le_induction with
    | base => exact begin_history hcP hCP hpos hb hk L
    | succ j hj ih =>
      have hj' := Nat.le_of_succ_le hjm
      obtain ⟨S,Z,hh⟩ := ih hj'
      have hB := hh.2.2.1 j hj le_rfl
      have hfull := hbound hj hj' hh
      have hglobal (i) : cP/2 ≤ (Z j i).im ∧ ‖Z j i‖ ≤ 2*CP := by
        by_cases hi : i ∈ (S j).active
        · exact ⟨(hfull.1 i hi).2.1,(hfull.1 i hi).2.2.2⟩
        · exact hB.inactive i hi
      have hstep := hrise j hj hjm (S j) (Z j)
      rw [← htj j hj,← htj (j+1) (by omega)] at hstep
      have hsm : t j < t₁ := (stageScale_anti hu m hj).trans_lt (hinit.trans_lt ht')
      obtain ⟨s',z,hb',hs⟩ := hadv (stageScale_anti hu m (Nat.le_succ j)) hsm
        hglobal (hstep hB.position hfull hglobal)
      exact hh.append hj hb' hs
  have hnm : n₀ ≤ m := by unfold n₀; omega
  obtain ⟨S,Z,hh⟩ := hall m hnm le_rfl
  refine ⟨S m,Z m,?_,hbound hnm le_rfl hh⟩
  rw [← final_scale]
  exact (hh.2.2.1 m hnm le_rfl).position

end Anderson.Scheduling.Schedule.Replay
