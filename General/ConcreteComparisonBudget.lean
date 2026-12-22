module

public import General.ConcreteComparisonTickets

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Arrange all constants, including the clearing probability threshold,
before the disorder, energy and volume are selected. -/
noncomputable section
namespace Anderson
open MeasureTheory Scales Scheduling Filter Topology AndersonAC
open OAI.Anderson Split Sweep
open Scheduling.Schedule

namespace Scheduling.Schedule.Replay

def AdmissibleLinks (d : ℕ) (cP CP cL CL C₀ C M c B w : ℝ) (N : ℕ) : Prop :=
  ∀ {P : Law} {m : ℕ} {S g E : ℝ} (W : Split P (rarity d))
    (T : ∀ i : Block d m g, PreScore i S) (U : Anchors d m g) (J : Journal d m) (R : Record d m)
    (hd : 2 ≤ d) (hg : 0 < g) (_hs : g ≤ 1) (hk : d ≤ startDepth g) (hm : 4*startDepth g ≤ m),
    N ≤ startDepth g → initial g m < w → initial g m ≤ Metric.smallLevel →
    (∀ ω, CountBound J R g ω) →
    LinkedStages W T U E cP CP cL CL C₀ C hd hg hk hm J R →
    Clearing W T U E cP CP cL CL C₀ C M c B J R

def Accepts (d : ℕ) (cP CP cL CL C₀ C : ℝ) : Prop :=
  ∃ (M c B w : ℝ) (N : ℕ), 1 ≤ M ∧ 0 < c ∧ 1 ≤ B ∧ 0 < w ∧
    AdmissibleLinks d cP CP cL CL C₀ C M c B w N

end Scheduling.Schedule.Replay

theorem TicketBranches.physical_of_accepts {e₂ : ℝ} (h : TicketBranches e₂)
    (haccept : ∀ (d : ℕ) {cP CP cL CL C₀ C : ℝ}, 3 ≤ d → 0 < cP →
      0 < cL → 0 < CL → 0 < C₀ → 2 ≤ C → CP ≤ C → 1/C ≤ cP →
      Replay.Accepts d cP CP cL CL C₀ C) :
    PhysicalBranches e₂ := by
  intro d hd P hm hv W A p a cP CP cL CL C₀ C H S
    hA hp ha hcP hcp hcL hCL hC₀ hC hCP hPC hLC hH hS hS'
  obtain ⟨M,c,B,w,L,hM,hc,hB,hw,hadmit⟩ :=
    haccept d hd hcP hcL hCL hC₀ hC hCP hPC
  obtain ⟨a',K,lag,t,N,ha',hK,haK,hlag,ht,hbranch⟩ :=
    h d hd P hm hv W A p a cP CP cL CL C₀ C H S
      hA hp ha hcP hcp hcL hCL hC₀ hC hCP hPC hLC hH hS hS'
  obtain ⟨v,hv',hmixed⟩ := Replay.mixed_small W hd ha' hK haK hlag
  refine ⟨M,c,B,S6.clearingExponent d,min w (min v t),max L N,hM,hc,hB,
    AgentS6.clearingExponent_pos d hd,lt_min hw (lt_min hv' ht),?_⟩
  intro g m hg hs hn hm' hsmall hsmall' hrepair hcover hcharge E hE r T U hT
  obtain ⟨hw',hvt⟩ := lt_min_iff.mp hsmall
  obtain ⟨hv'',ht'⟩ := lt_min_iff.mp hvt
  obtain ⟨J,D,replacement,hmix,hfinal,hordinary,hlinks⟩ :=
    hbranch hg hs (by omega) hm' ht' hsmall' hrepair hcover hcharge E hE r T U hT
  refine ⟨J,Replay.trialRecord D replacement,
    hmixed g hg hs (by omega) m hm' hv''.le hmix,hfinal,hordinary,?_⟩
  exact hadmit W T U J _ (by omega) hg (by linarith) (by omega) hm'
    (by omega) hw' hsmall' (Replay.trialRecord_count D replacement J) hlinks

end Anderson
