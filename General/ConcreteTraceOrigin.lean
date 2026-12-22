module

public import General.ClearLane
public import General.ConcreteDecayRescue
public import General.ConcreteTraceSelection

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Eligibility of a heat job on a fixed piece. The old potential
selects the damping, while the current potential supplies the real
Schur matrix. Both are known before this job is performed. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Origin
open MeasureTheory Scales Split AndersonAC S78
open scoped Classical

variable {P : Law} {d m j n : ℕ} {S g E cP C : ℝ} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g} {X : Script d m g}
  {b : Piece d m (j+1) n g}

def a (o : Origin W T U X j b) (E C : ℝ) (ω : Sample d m) : b.live → ℂ :=
  heatRef b.live o.old E (level g j m) C (o.V ω)

def M (_o : Origin W T U X j b) (E : ℝ) (ω : Sample d m) : Matrix b.live b.live ℝ :=
  heatMatrix b.live E (b.V ω)

def B (o : Origin W T U X j b) (z : Torus d m) : Finset b.live :=
  Metric.chosenCore (j+1) o.marked b.live z

def accept (o : Origin W T U X j b) (z : Torus d m) (E cP C : ℝ) : Set (Sample d m) :=
  {ω | ω ∈ b.domain ∧ (Metric.group (j+1) o.marked z).Nonempty ∧
    goodHeat cP C (level g (j+1) m) heatLag (o.a E C ω) (o.M E ω)}

variable (o : Origin W T U X j b)

theorem a_known (E : ℝ) (hg : 0 < g) (hC : 0 < C) :
    Measurable[b.space] (o.a E C) := by
  let _ : MeasurableSpace (Sample d m) := b.space
  exact (measurable_heatRef b.live o.old E (level_pos hg _ _) hC).comp o.known

theorem M_known (E : ℝ) : Measurable[b.space] (o.M E) := by
  let _ : MeasurableSpace (Sample d m) := b.space
  exact (measurable_heatMatrix b.live E).comp b.potential

theorem accept_known (z : Torus d m) (E cP C : ℝ) (hg : 0 < g) (hC : 0 < C) :
    MeasurableSet[b.space] (o.accept z E cP C) := by
  let _ : MeasurableSpace (Sample d m) := b.space
  have hc : MeasurableSet {_ω : Sample d m | (Metric.group (j+1) o.marked z).Nonempty} := by
    by_cases h : (Metric.group (j+1) o.marked z).Nonempty <;> simp [h]
  exact b.retained.inter (hc.inter (goodHeat_measurable (o.a_known E hg hC) (o.M_known E)))

theorem accept_sub (z : Torus d m) (E cP C : ℝ) : o.accept z E cP C ⊆ b.domain :=
  fun _ h => h.1

theorem B_chosen (z : Torus d m) (x : b.live) :
    x ∈ o.B z ↔ x.val ∈ Metric.group (j+1) o.marked z := Metric.mem_chosenCore _

end Anderson.Scheduling.Schedule.Replay.Origin
