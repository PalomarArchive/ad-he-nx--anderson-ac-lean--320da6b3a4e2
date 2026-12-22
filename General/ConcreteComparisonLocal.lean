module

public import General.ConcreteComparisonWave
public import General.ConcreteDecayAssembly

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Reduction for a construction using the actual stopped trials.
Only the local, guarded agreement with successful trials appears in
the finite premise. All stages of the clearing induction are included. -/
noncomputable section
namespace Anderson
open MeasureTheory Scales Scheduling Filter Topology AndersonAC
open OAI.Anderson Split Sweep
open Scheduling.Schedule

namespace Scheduling.Schedule.Replay
open Anderson.Scheduling.Schedule.Replay.Metric

set_option maxHeartbeats 2600000 in
theorem accepts (d : ℕ) {cP CP cL CL C₀ C : ℝ} (hd : 3 ≤ d) (hcP : 0 < cP)
    (hcL : 0 < cL) (hCL : 0 < CL) (hC₀ : 0 < C₀) (hC : 2 ≤ C) (hCP : CP ≤ C) (hpc : 1/C ≤ cP) :
    Accepts d cP CP cL CL C₀ C := by
  obtain ⟨L,_,N,hass⟩ := assembly d hd hcP
  obtain ⟨D,_,c,u,hgate⟩ := ingress d hcP hC₀ CP cL CL C
  let M := max L D
  have h := hgate M (le_max_right _ _)
  obtain ⟨v,hv,hcommit⟩ := commit_wave d hd h.upper h.lower (show 0 ≤ (1:ℝ) by norm_num)
  refine ⟨M,c,1,min u v,N,h.upper,h.lower,le_rfl,lt_min h.positive hv,?_⟩
  intro P m S g E W T U J R hd' hg hs hk hm hN hsmall hsmall' hcount hlinks
  obtain ⟨hu,hv'⟩ := lt_min_iff.mp hsmall
  have hall := ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj =>
    ae_all_iff.mpr fun hjm => hlinks j hj hjm
  filter_upwards [W.terminal_inverses (ranks capacity) d m hg E,hall] with ω hinv ho
  intro _ _ j hj hjm old sw r t t' p hp hb hr hsw hi
  let X := route W T U J R ω hd' hg hk hm hj hjm
  have ht : 0 < t' := level_pos hg _ _
  have ht' : t' < v := (level_le_start hg (show startDepth g ≤ j+1 by omega) m).trans_lt hv'
  have ht₀ := (level_pos hg (startDepth g) m).trans_eq (level_start g m)
  let b := initial g m * t'
  have hb' : b ≤ t' := mul_le_of_le_one_left ht.le (hsmall'.trans smallLevel_le_one)
  have had := h.admit hg hs (by omega) hj hjm.le hu (one_le_two.trans hC) hCP hpc hcL hCL hC₀ hb hi
  have hpre : X.Prefixes ω E t' b M c 1 r sw := by
    intro n hn
    exact hass W T U J R ω j sw r b hd' hg hk hm hj hjm n (le_max_left _ _)
      h.lower h.mass h.rate h.balance le_rfl hs hN hsmall' (hu.le.trans h.scale) (hcount ω)
      (fun i => ⟨(hr i).1,(hr i).2.trans h.size⟩) (mul_pos ht₀ ht) hb' hsw had hinv hn
  exact hcommit X ω ht ht' hcP (fun i => (hr i).1) hsw hpre
    (ho j hj hjm old sw r hp hb hr hsw hi)

end Scheduling.Schedule.Replay

theorem TicketBranches.physical {e₂ : ℝ} (h : TicketBranches e₂) : PhysicalBranches e₂ :=
  h.physical_of_accepts Replay.accepts

theorem TicketBranches.numerical {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (h : TicketBranches e₂) : NumericalTrials e₂ :=
  h.physical.numerical he

theorem TicketBranches.interval {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (h : TicketBranches e₂) : IntervalClaim e₂ :=
  h.physical.interval he

theorem TicketBranches.tup0035 {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (h : TicketBranches e₂) : TUP0035 :=
  h.physical.tup0035 he

end Anderson
