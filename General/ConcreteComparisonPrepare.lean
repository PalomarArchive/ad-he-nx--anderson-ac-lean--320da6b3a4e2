module

public import General.ConcreteComparisonTests
public import General.ConcreteTraceUniform

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Combine the actual ordinary and terminal commitments with the
successes in the intervening clearing waves. The induction begins at
the reset immediately after the preliminary pass. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Sweep OAI.Anderson AndersonAC Filter

variable {P : Law} {d m : ℕ} {S g H K C A cP CP cL CL C₀ E t₀ M c B q : ℝ}
  {W : Split P (rarity d)} {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g}
  {J : Journal d m} {R : Record d m}

set_option maxHeartbeats 1300000 in
theorem Tests.prepare (h : Tests W (cP/2) (2*CP) (cL/2) (2*CL) C₀ C K H S t₀)
    (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hk : d ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (ht : initial g m < t₀) (hf : ChargeBound d m C)
    (hseed : ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
      Seed E g cP CP cL CL C₀ (firstState T ω))
    (hcomm : OrdinaryCommit W T U J R E (cP/2) (2*CP) (cL/2) (2*CL) C₀ H S W.inputConstant)
    (hclear : Clearing W T U E (cP/2) (2*CP) (cL/2) (2*CL) C₀ C M c B J R) :
    Preparation W T U J R E cP CP cL CL C₀ M c B := by
  have hn := hd.trans hk
  have h₁ := initial_small hg hs hn (show startDepth g ≤ m by omega)
  filter_upwards [hseed,hcomm,hclear] with ω h₀ hc hr
  intro hempty hgood
  refine ⟨by rw [states_first]; exact h₀,?_⟩
  intro j hj hjm old r hp hb hbound
  let p := states W T U J R j ω
  let ξ := deltaValue W U J R j ω p
  let _ := inhabited_of_initial hb
  obtain ⟨hξ,G,L,hG⟩ := hc j hj hjm old r hp hb
  have hsmall := (Metric.level_le_start hg hj m).trans_lt ht
  have hpass := ordinaryPass_of_commit hd hg hs hn hj hjm.le h.constants h.guards hsmall hf
    hp hb hξ hG
  obtain ⟨sw,hpos,hi⟩ := h.install p old r ξ (by omega) hg hs hj hjm.le h₁ hsmall hp hb hξ hpass
  have hmid : Positioned (middle W U J R j ω p) E (level g (j+1) m) sw r := by
    refine ⟨hpos.active,?_,hpos.damped⟩
    rw [show (middle W U J R j ω p).V = (p.advance g j m ξ).V by
      funext i
      simp [middle,midway,Potential.advance,Potential.markPending,ξ]]
    exact hpos.matrix
  obtain ⟨k,b,I,hM,hl,hB,he,hnxt⟩ := hr hempty hgood j hj hjm old sw r hp hb hbound hmid hi
  exact ⟨k,b,C,I,hM,hl,hB,he.symm ▸ hi,hnxt⟩

theorem Tests.finish (h : Tests W (cP/2) (2*CP) (cL/2) (2*CL) C₀ C K H S t₀)
    (hpos : 0 < t₀) (hd : 3 ≤ d) (hcP : 0 < cP) (hCP : cP ≤ CP) (hcL : 0 < cL) (hCL : 0 < CL)
    (hC₀ : 4/cP^2+1 ≤ C₀) (hM : 1 ≤ M) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ N : ℕ, ∃ t > 0, ∀ {g : ℝ} {m : ℕ} {E q : ℝ}
      (T : ∀ i : Block d m g, PreScore i S) (U : Anchors d m g),
    0 < g → g ≤ 1/2 → d ≤ startDepth g → N ≤ startDepth g → 4*startDepth g ≤ m →
    initial g m < t → ChargeBound d m C →
    (∀ᵐ ω ∂W.random (ranks capacity) (Torus d m), Seed E g cP CP cL CL C₀ (firstState T ω)) →
    BranchGoal W T U E (cP/2) (2*CP) (cL/2) (2*CL) C₀ H q
      (Clearing W T U E (cP/2) (2*CP) (cL/2) (2*CL) C₀ C M c B) →
    ∃ (J : Journal d m) (R : Record d m),
      mixed W J g S q ∧ LocalResidual W T U J R E C H := by
  obtain ⟨N,v,hv,hfin⟩ := final_position d hd hcP hCP hcL hCL hC₀ hM hc hB
  refine ⟨N,min t₀ v,lt_min hpos hv,?_⟩
  intro g m E q T U hg hs hk hn hm ht hf hseed hgoal
  obtain ⟨J,R,hj,hfinal,hcomm,hclear⟩ := hgoal
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  have hs₁ : g ≤ 1 := by linarith
  have hp := h.prepare (by omega) hg hs₁ hk hm ht₁ hf hseed hcomm hclear
  have hposition := hfin W T U J R E hg hs₁ hn hm ht₂ hp
  have hlast : 2*height g m < t₀ := by
    have hh := Metric.level_le_start hg (show startDepth g ≤ m by omega) m
    rw [show 2*height g m = level g m m by
      rw [level,← height_eq (show startDepth g ≤ m by omega),two_mul]]
    exact hh.trans_lt ht₁
  have htest := finalTests_of_commit (by omega) hg hs hk hm h.constants h.guards hlast hf hfinal
  exact ⟨J,R,hj,local_of_final W T U J R h.constants.p h.constants.inv hposition htest⟩

end Anderson.Scheduling.Schedule.Replay
