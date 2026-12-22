module

public import General.ConcreteTraceAgreement

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Local agreement with the physical trial passes through all later
script extensions. In particular it remains valid at the final script. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Script
open MeasureTheory Scales Split AndersonAC S78
open scoped Classical

variable {P : Law} {d m j a : ℕ} {S g E cP C : ℝ} {X Y : Script d m g} {z : Torus d m}

theorem succeeded (D : Trials d m (level g (j+1) m)) {k : D.K} {ω : Sample d m}
    (h : ω ∈ D.domain k) (hflag : X.J.event ((j+1,1),z) = D.failure)
    (hz : z ∉ bad X.J (j+1) ω) : (D.q k).outcome ω = .done := by
  have hn : (D.q k).outcome ω ≠ .fail := by
    intro he
    exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hflag.symm ▸ (D.failure_on h).mpr he⟩)
  cases eq : (D.q k).outcome ω with
  | done => rfl
  | fail => exact False.elim (hn eq)

variable (W : Split P (rarity d)) (T : ∀ i : Block d m g, PreScore i S) (U : Anchors d m g)

namespace Keeps
variable (h : X.Keeps Y a)
include h

theorem same_live (ha : atSite (j+1) 1 z ≤ a) (ω : Sample d m) :
    live W T U Y j z ω = live W T U X j z ω := by
  have h₀ : laneEnd d m (j+1) 0 ≤ a := by
    rw [(lane_succ _).1]
    exact (lane_bounds _ _ z).1.trans ha
  have h₁ := (beforeOrdinary j).trans ((lane_le _ _).trans h₀)
  have hi := congrFun (h.same_interim W T U h₀) ω
  have hp := congrFun (h.same_play W T U h₁) ω
  let A := (interim W T U X j ω).pending
  let L := (play W T U X j ω).live
  have he (b) (hb : atSite (j+1) 1 b < atSite (j+1) 1 z) :
      b ∈ bad Y.J (j+1) ω ↔ b ∈ bad X.J (j+1) ω := by
    simp only [bad,Finset.mem_filter,h.flag _ _ _ (hb.trans_le ha)]
  have he' (b) (hb : atSite (j+1) 1 b < atSite (j+1) 1 z) :
      Metric.footprint (j+1) A L (Y.R.inspect (j+1) ω) b =
      Metric.footprint (j+1) A L (X.R.inspect (j+1) ω) b := by
    apply Metric.footprint_congr
    change (Y.D _ _).inspected ω = (X.D _ _).inspected ω
    rw [h.trials _ _ (hb.trans_le ha)]
  change Metric.during Y.J Y.R (j+1) ω (interim W T U Y j ω).pending
      (play W T U Y j ω).live _ = Metric.during X.J X.R (j+1) ω A L _
  rw [hi,hp]
  ext i
  rw [Metric.during_mem _ _ _ _ _ _ (by omega),Metric.during_mem _ _ _ _ _ _ (by omega)]
  apply and_congr_right
  intro _
  constructor
  · intro hn b hb hh
    rw [← he' b hh]
    exact hn b (fun h => hb ((he b hh).mp h)) hh
  · intro hn b hb hh
    rw [he' b hh]
    exact hn b (fun h => hb ((he b hh).mpr h)) hh

theorem same_values (ha : atSite (j+1) 1 z ≤ a) (ω : Sample d m) :
    Script.values W T U Y j z ω = Script.values W T U X j z ω := by
  have h₀ : laneEnd d m (j+1) 0 ≤ a := by
    rw [(lane_succ _).1]
    exact (lane_bounds _ _ z).1.trans ha
  funext i
  rw [Script.values,Script.values,h.same_live W T U ha,h.same_interim W T U h₀]

variable {W T U}

theorem agrees (ha : atSite (j+1) 1 z < a) (hx : Agrees W T U X E cP C j z) :
    Agrees W T U Y E cP C j z := by
  have h₀ : laneEnd d m (j+1) 0 ≤ a := by
    rw [(lane_succ _).1]
    exact (lane_bounds _ _ z).1.trans ha.le
  filter_upwards [hx] with ω ho
  have he : z ∈ bad Y.J (j+1) ω ↔ z ∈ bad X.J (j+1) ω := by
    simp only [bad,Finset.mem_filter,h.flag _ _ _ ha]
  rw [he,h.same_interim W T U h₀,h.same_play W T U ((beforeOrdinary j).trans ((lane_le _ _).trans h₀)),
    h.same_live W T U ha.le,h.same_values W T U ha.le,h.trials _ _ ha]
  exact ho

end Keeps
end Anderson.Scheduling.Schedule.Replay.Script
