module

public import General.StageTrace

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! From local stage operations to the numerical plan. Every late
birth is counted. The end test is on the matrix actually written by
the final residual pass, and receives emptiness of the pending set. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History

variable {P : Law} {d m : ℕ} {H g Ch E : ℝ} {W : Split P (rarity d)}
variable {b : S9.CertificateBounds}

structure Finish (S : Stages W H Ch g m) (E : ℝ) (b : S9.CertificateBounds) where
  extra : Finset ℕ
  bound : (extra.card : ℝ) ≤ ((m:ℝ)+1) * (4:ℝ)^(20*d*m)
  after : ∀ i ∈ extra, m/2 ≤ S.process.scale i
  endpoint : ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    let s := S.states m ω
    let V := Potential.grid (Potential.lastValues W g ω.2 m s)
    S9.allPrincipalInvertible V E → s.pending = ∅ →
    (∀ i ∈ extra, ω ∉ S.process.event i) →
    EndpointControl V E (height g m) b

namespace Stages
variable (S : Stages W H Ch g m)

def late (F : Finish S E b) : Finset ℕ := (lateLabels d m).image S.slot ∪ F.extra

theorem count_late (F : Finish S E b) :
    ((S.late F).card : ℝ) ≤ 3 * ((m:ℝ)+1) * (4:ℝ)^(20*d*m) := by
  have hh : ((S.late F).card : ℝ) ≤ (((lateLabels d m).image S.slot).card : ℝ) + F.extra.card := by
    exact_mod_cast Finset.card_union_le ((lateLabels d m).image S.slot) F.extra
  exact hh.trans ((add_le_add (late_count S.slot) F.bound).trans_eq (by ring))

theorem after_midpoint (F : Finish S E b) (i : ℕ) (hi : i ∈ S.late F) :
    m/2 ≤ S.process.scale i := by
  rcases Finset.mem_union.mp hi with h|h
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    have he : S.process.scale (S.slot a) = a.scale :=
      place_scale S.anchors S.scores S.later S.link S.index S.scale _
    rw [he]
    exact (lateLabels_mem a).mp ha |>.1.le
  · exact F.after i h

theorem endpoint (F : Finish S E b) (hd : 1 ≤ d) (hC : (d:ℝ) ≤ Ch)
    (hg : 0 < g) (hn : 1 ≤ startDepth g) (hm : 4*startDepth g ≤ m) :
    ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
      S9.allPrincipalInvertible (W.physical d m g ω) E →
      Survives (S.marks hd (by omega) hC).trace S.process (S.late F) ω →
      EndpointControl (W.physical d m g ω) E (height g m) b := by
  filter_upwards [F.endpoint,S.tracks hg (by omega)] with ω hF ht
  intro hi hs
  have hclear := cleared_at_end (S.marks hd (by omega) hC).trace S.process S.slot
    (fun _ => Set.Subset.refl _) (by omega) (extra := F.extra) hs
  have hp : (S.states m ω).pending = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hclear x ⟨by omega,le_rfl,hx⟩
  have he := Potential.final_grid (ω := ω) ht hp
  dsimp only at hF
  rw [he] at hF
  exact hF hi hp (fun i hi => hs.2 i (Finset.mem_union.mpr (Or.inr hi)))

def trialPlan (F : Finish S E b) (hd : 1 ≤ d) (hC : (d:ℝ) ≤ Ch)
    (hg : 0 < g) (hn : 1 ≤ startDepth g) (hm : 4*startDepth g ≤ m)
    {a c : ℝ} (he : ∀ i, W.LocalEstimate (ranks capacity) g a c S.process i) :
    W.TrialPlan (ranks capacity) g E b Ch a c 3 m where
  trace := (S.marks hd (by omega) hC).trace
  C := rfl
  measurable := S.snapshot_measurable
  births := occurrence_measurable S.anchors S.scores S.later S.link S.index
  process := S.process
  slot := S.slot
  inj := place_inj S.anchors S.index S.index.injective
  index := place_scale S.anchors S.scores S.later S.link S.index S.scale
  birth_in := fun _ => Set.Subset.refl _
  estimates := he
  late := S.late F
  count := S.count_late F
  after := S.after_midpoint F
  endpoint := S.endpoint F hd hC hg hn hm

end Stages
end Anderson.Scheduling
