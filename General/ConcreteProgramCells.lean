module

public import General.ConcreteProgramPhysical
public import General.ConcreteProgramMixed
public import General.ConcreteDecayLog

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A physical branch cover gives a chronological adaptive clearing
estimate. No separate measurability assumptions on inspections or
per-wave cardinality bounds are needed. The remaining analytic input
is a uniform upper tail for the stopped trial with its true envelope. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History CT
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

variable {P : Law} {d m j : ℕ} {g H c K C r : ℝ} {qlag : ℝ → ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (V : Anchors d m g)
    (J : Journal d m)
    (D : ∀ j, Torus d m → Trials d m (level g j m))
    (replacement : ℕ → Sample d m → Torus d m → ℝ)

def HeatStart {U : Sites d m} (t : ℝ) (qlag : ℝ → ℝ)
    (a : Sample d m → U → ℂ) (G : Sample d m → Matrix U U ℂ) : Prop :=
  (∀ ω x, S6.fourthRow (S6.scaledInverse t (G ω)) x ≤ (4/5) * S6.fourthCap t) ∧
  (∀ ω x, ‖G ω x x - a ω x‖ ≤ qlag t * t ^ S6.betaW)

/-- A finite-volume tail statement. The constants for the broad
damping window are fixed. The residual support constant in the
local input is allowed to be logarithmic in t. -/
def HeatTail (m : ℕ) (c K : ℝ) (qlag : ℝ → ℝ) (r t₀ : ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → t ≤ t₀ →
    ∀ (μ : Measure (Sample d m)) [IsProbabilityMeasure μ]
      {U : Sites d m} {B : Finset U}
      {a : Sample d m → U → ℂ} {G : Sample d m → Matrix U U ℂ}
      {order : U ≃ Fin (Fintype.card U)} (q : S6.StoppedTrial B t a G order) (ell : ℝ),
    1 ≤ B.card → (B.card:ℝ) ≤ S6.coreCap d t →
    (∀ ω, S6.BroadBounds c K (a ω)) →
    HeatStart t qlag a G →
    S6.TrialLocalInput q μ d (SolS6.localizationRate d c) (trialBudget W.C c K d t) 9
      (physicalDist U) (collapsed q) ell →
    ∀ᵐ ω ∂μ, S6.conditionalProbability μ (q.history 0) {ω | q.outcome ω = .fail} ω ≤
      Real.exp (-(t ^ (-r)))

def ClearingCells (c K : ℝ) (qlag : ℝ → ℝ) (i : ℕ) : Prop :=
  ∃ (j : ℕ) (z : Torus d m),
    decode d m i = ((j+1,1),z) ∧ startDepth g ≤ j ∧ 2*(j+1) ≤ m ∧
    J.event ((j+1,1),z) = (D (j+1) z).failure ∧
    let L := D (j+1) z
    ∀ k, 0 < (W.random (ranks capacity) _).real (L.domain k) →
      TrialEntry W T V J (trialRecord D replacement) (L.q k) (L.domain k) i z c K ∧
      HeatStart (level g (j+1) m) qlag (L.r k) (L.G k)

variable {W T V J D replacement}

theorem ClearingCells.heat {i : ℕ}
    (cells : ClearingCells W T V J D replacement c K qlag i)
    (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1/2) (hn : 9 ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (h : initial g m ≤ Metric.smallLevel) (hc : 0 < c)
    (ht : initial g m < pivotScale d c K)
    (htail : HeatTail W m c K qlag r (initial g m)) : heat W J g r i := by
  obtain ⟨j,z,he,hj,hj',hf,hcell⟩ := cells
  let L := D (j+1) z
  have hsmall := Metric.level_le_start hg (show startDepth g ≤ j+1 by omega) m
  unfold Replay.heat
  rw [he]
  refine ⟨rfl,by dsimp; omega,hj',L.K,L.countable,L.domain,L.measurable,L.disjoint,?_,?_⟩
  · intro ω hw
    change ω ∈ J.event ((j+1,1),z) at hw
    rw [hf] at hw
    obtain ⟨k,hk,_⟩ := hw
    exact mem_iUnion.mpr ⟨k,hk⟩
  · intro k hp
    obtain ⟨E,hstart⟩ := hcell k hp
    let q := L.q k
    refine ⟨q.history 0,{ω | q.outcome ω = .fail},q.history.le _,?_,?_,?_,?_⟩
    · intro A hA
      exact ⟨L.domain k ∩ A,E.past hd (by omega) (by omega) hA,by rw [← inter_assoc,inter_self]⟩
    · exact q.outcome_measurable (show MeasurableSet ({.fail} : Set S6.TrialOutcome) by trivial)
    · intro ω hw
      apply (L.failure_on hw.1).mp
      exact hf ▸ hw.2
    · obtain ⟨hB,hB',hlocal⟩ := E.localInput hp (trialRecord_count D replacement J)
        hd hg hs hn hm hj hj' h hc (lt_of_le_of_lt hsmall ht)
      have := W.conditioned_prob (ranks capacity) hp
      exact htail _ (level_pos hg _ _) hsmall (W.conditioned (ranks capacity) (L.domain k))
        q (inspectionRadius (j+1)) hB hB' E.start.broad hstart hlocal

theorem mixed_of_clearing
    (cells : ∀ i, J.cells W g C i ∨ ClearingCells W T V J D replacement c K qlag i)
    (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1/2) (hn : 9 ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (h : initial g m ≤ Metric.smallLevel) (hc : 0 < c)
    (ht : initial g m < pivotScale d c K)
    (htail : HeatTail W m c K qlag r (initial g m)) : mixed W J g C r :=
  fun i => (cells i).imp_right fun H => H.heat hd hg hs hn hm h hc ht htail

end Anderson.Scheduling.Schedule.Replay
