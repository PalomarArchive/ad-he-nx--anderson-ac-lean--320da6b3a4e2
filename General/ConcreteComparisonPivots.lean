module

public import General.ConcreteDecayRollback
public import General.ConcreteDecayOutcome
public import General.ConcreteProgramPhysical

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A single witness of the initial active set and core is enough.
The locality estimate for that witness applies to every run of the
stopped trial. In particular every queried site has an unread stream. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Rescue
open MeasureTheory Scales Split AndersonAC AndersonAC.S78 History CT

structure Window (d m j : ℕ) (g c K : ℝ) : Prop where
  dim : 1 ≤ d
  pos : 0 < g
  small : g ≤ 1/2
  depth : 9 ≤ startDepth g
  volume : 4*startDepth g ≤ m
  lower : startDepth g ≤ j
  upper : 2*(j+1) ≤ m
  level : initial g m ≤ Metric.smallLevel
  mass : 0 < c
  pivot : Scales.level g (j+1) m < pivotScale d c K

variable {P : Law} {d m j : ℕ} {g H c K : ℝ} (W : Split P (rarity d))
  (T : ∀ b : Block d m g, PreScore b H) (V : Anchors d m g) (J : Journal d m) (R : Record d m)
  {U A A' F : Sites d m} {M : Inspections d m} {B : Finset U} {z : Torus d m}
  {r : Sample d m → U → ℂ} {G : Sample d m → Matrix U U ℂ} {order : U ≃ Fin (Fintype.card U)}

def Unread (A' : Sites d m)
    (q : S6.StoppedTrial B (level g (j+1) m) r G order) : Prop :=
  ∀ ω k, k < q.stop ω → (q.pivot k ω).val ∉ A'

theorem pivots (w : Window d m j g c K) (ω₀ : Sample d m)
    (hc : CountBound J R g ω₀)
    (p : Metric.Prefix A (states W T V J R j ω₀).live M F z (j+1) U B (level g (j+1) m))
    (hf : ∀ x : U, x.val ∉ A →
      S6.distanceToCore (physicalDist U) B x < inspectionRadius (j+1) / 2 → x.val ∉ A')
    {q : S6.StoppedTrial B (level g (j+1) m) r G order} (hp : PhysicalTrial q c K) :
    (∀ ω, Metric.Located q ω (j+1)) ∧ Unread A' q := by
  obtain ⟨hd,hg,hs,hn,hm,hj,hj',hsmall,hc',ht⟩ := w
  have hs' : g ≤ 1 := by linarith
  have hold := states_metric_strong W T V J R hd hg hs' (by omega) hm hsmall ω₀ hc hj (by omega)
  have he := p.locality q hd hg hs' (by omega) hj (by omega) hsmall hc' ht hp hold
  exact ⟨fun ω k hk => (he k ω hk).1,
    fun ω k hk => hf _ (he k ω hk).2 (he k ω hk).1⟩

end Anderson.Scheduling.Schedule.Replay.Rescue
