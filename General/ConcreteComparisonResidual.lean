module

public import General.ConcreteComparisonInput
public import General.ConcreteProgramMinors

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! On every accepted run the queried principal minors only see
unread tails. Almost sure nonsingularity on those tails identifies
every queried residual with the true clearing increment. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Rescue
open MeasureTheory Scales Split AndersonAC AndersonAC.S78 History CT
open scoped Classical

variable {P : Law} {d m j i : ℕ} {g H c K : ℝ} {U A' : Sites d m} {qlag : ℝ → ℝ}
  (X : Branch U A' g c K j i qlag) (W : Split P (rarity d))

theorem Branch.residual (w : Window d m j g c K) {q : (X.input W w).trial}
    (h : (X.input W w).Realizes q) (hp : Unread A' q) :
    ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m), ∀ k, k < q.stop ω →
      q.residual k ω = tail W g (j+1) (q.pivot k ω) ω := by
  filter_upwards [readable_minors W w.pos X.matrix] with ω ho
  intro k hk
  apply h.values ω k hk
  intro T hT
  apply ho
  intro x hx
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp (hT hx)
  exact hp ω n (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hk)

variable (T : ∀ b : Block d m g, PreScore b H) (V : Anchors d m g)
    (J : Journal d m) (R : Record d m)

set_option maxHeartbeats 1500000 in
theorem Branch.ready (w : Window d m j g c K) (ω₀ : Sample d m)
    {D : Set (Sample d m)} {A F : Sites d m} {M' : Inspections d m} {z : Torus d m}
    (hw : ω₀ ∈ D) (hc : CountBound J R g ω₀)
    (hA : A = (middle W V J R j ω₀ (states W T V J R j ω₀)).pending)
    (p : Metric.Prefix A (states W T V J R j ω₀).live M' F z (j+1) U X.core (level g (j+1) m))
    (hf : ∀ x : U, x.val ∉ A →
      S6.distanceToCore (physicalDist U) X.core x < inspectionRadius (j+1) / 2 → x.val ∉ A')
    (hd : MeasurableSet[info g i (liveAccess g (j+1) U A')] D)
    (he : ∀ l < i, MeasurableSet[info g i (liveAccess g (j+1) U A')]
      (D ∩ J.event (decode d m l)))
    {q : (X.input W w).trial} (h : (X.input W w).Realizes q) :
    TrialEntry W T V J R q D i z c K ∧
    HeatStart (level g (j+1) m) qlag X.a
      (fun ω => S6.activeInverse (X.M ω) (level g (j+1) m) (X.a ω)) ∧
    ∀ ω, Metric.Located q ω (j+1) := by
  have hp := physical_of_good X.good X.hops q
  obtain ⟨hl,hu⟩ := pivots W T V J R w ω₀ hc p hf hp
  have hv := X.residual W w h hu
  have h₀ : q.history 0 = info g i (liveAccess g (j+1) U A') := h.initial
  refine ⟨⟨hp,⟨ω₀,M',F,A,A',hw,hA,p,hf,h₀⟩,h.queries,?_,h.bounded,?_,?_⟩,
    start_of_good X.good,hl⟩
  · filter_upwards [hv] with ω hω
    exact fun _ => hω
  · rwa [h₀]
  · rwa [h₀]

end Anderson.Scheduling.Schedule.Replay.Rescue
