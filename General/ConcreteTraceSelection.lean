module

public import General.ConcreteTraceWrite

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A selected branch supplies the actual trial data on every
successful representative. Its almost-sure query identities hold
simultaneously on the countably many used cells. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Script
open MeasureTheory Scales Split AndersonAC S78
open scoped Classical

variable {P : Law} {d m j a : ℕ} {S g E cP C c K : ℝ} {qlag : ℝ → ℝ}
  {X Y : Script d m g} {z : Torus d m} {D : Trials d m (level g (j+1) m)}
  (W : Split P (rarity d)) (T : ∀ i : Block d m g, PreScore i S)
  (U : Anchors d m g)

def Selection (X : Script d m g) (j : ℕ) (z : Torus d m) (D : Trials d m (level g (j+1) m))
    (E cP C : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (Metric.group (j+1) (interim W T U X j ω).pending z).Nonempty →
    let p := play W T U X j ω
    let L := live W T U X j z ω
    let V := values W T U X j z ω
    let a := fun S => heatRef S p.live E (level g j m) C p.V
    goodHeat cP C (level g (j+1) m) heatLag (a L) (heatMatrix L E V) →
    ∃ k, ω ∈ D.domain k ∧ D.U k = L ∧ (D.B k).Nonempty ∧
      (∀ b : D.U k, b ∈ D.B k ↔ b.val ∈ Metric.group (j+1) (interim W T U X j ω).pending z) ∧
      D.r k ω = a (D.U k) ∧
      D.G k ω = S6.activeInverse (heatMatrix (D.U k) E V) (level g (j+1) m) (a (D.U k)) ∧
      Metric.Located (D.q k) ω (j+1)

variable {W T U}

theorem Entries.reads (h : Entries W T U X j z D c K qlag) :
    ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m), ∀ k, ω ∈ D.domain k →
    ∀ l < (D.q k).stop ω, (D.q k).residual l ω =
      W.reveal.clearing g (j+1-startDepth g) (seeds ((D.q k).pivot l ω).val ω) := by
  let μ := W.random (ranks capacity) (Torus d m)
  have := D.countable
  refine ae_all_iff.mpr fun k => ?_
  by_cases hp : 0 < μ.real (D.domain k)
  · exact (h k hp).1.values
  have hz : μ (D.domain k) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    (le_antisymm (le_of_not_gt hp) measureReal_nonneg)
  have hn : ∀ᵐ ω ∂μ, ω ∉ D.domain k := ae_iff.mpr (by simpa using hz)
  filter_upwards [hn] with ω hw hω
  exact False.elim (hw hω)

theorem Selection.agrees (h : Selection W T U X j z D E cP C)
    (hentry : Entries W T U X j z D c K qlag)
    (he : (X.writeTrial j z D).Keeps Y a) (ha : atSite (j+1) 1 z < a) :
    Agrees W T U Y E cP C j z := by
  have hk := (X.writeTrial_keeps j z D).chain he ha.le
  obtain ⟨hflag,hd⟩ := trial_written he ha
  have h₀ : laneEnd d m (j+1) 0 ≤ atSite (j+1) 1 z := by
    rw [(lane_succ _).1]
    exact (lane_bounds _ _ z).1
  have h₁ := (beforeOrdinary j).trans ((lane_le _ _).trans h₀)
  filter_upwards [h,hentry.reads] with ω hsel hq
  intro hz
  rw [hk.same_interim W T U h₀,hk.same_play W T U h₁,hk.same_live W T U le_rfl,
    hk.same_values W T U le_rfl,hd]
  intro hg p L V a hgate D'
  obtain ⟨k,hmem,hU,hB,hchoose,href,hG,hloc⟩ := hsel hg hgate
  exact ⟨k,hmem,hU,hB,hchoose,href,hG,succeeded D hmem hflag hz,hloc,hq k hmem⟩

end Anderson.Scheduling.Schedule.Replay.Script
