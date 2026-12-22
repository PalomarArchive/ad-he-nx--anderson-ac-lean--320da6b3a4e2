module

public import General.ConcreteTraceIndividual
public import General.ConcreteContinuationVisible

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A trial outside its eligibility set records no inspections and no
failure. Within that set the single recorded pair is the pair of the
unique chosen trial. Both cases are visible with only the declared
footprint opened. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Current
open MeasureTheory Scales Split AndersonAC S78
open scoped Classical

variable {P : Law} {d m j n : ℕ} {S g : ℝ} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g} {X : Script d m g}
  {L : Pieces d m (j+1) n g} (o : ∀ k, Origin W T U X j (L.cell k))
  (z : Torus d m) (E cP C : ℝ)
  (I : ∀ k : Chosen o z E cP C, Individual (o k.val) z E C) (hg : 0 < g) (hC : 0 < C)

theorem hread
    (h : ∀ k : Chosen o z E cP C, ∀ I' (f : Bool),
      let b := L.cell k.val
      let F := Metric.footprint (j+1) (o k.val).marked (o k.val).old (fun _ => I') z
      MeasurableSet[info g (n+1) (liveAccess g (j+1) (b.live \ F) b.pending)]
        {ω | Metric.edits (I k).q ((I k).q.stop ω) ω = I' ∧
          ((I k).q.outcome ω = .fail ↔ f = true)}) :
    let D := trials o z E cP C I hg hC
    ∀ k I' (f : Bool),
      let b := L.cell k
      let F := Metric.footprint (j+1) (o k).marked (o k).old (fun _ => I') z
      MeasurableSet[info g (n+1) (liveAccess g (j+1) (b.live \ F) b.pending)]
        {ω | ω ∈ b.domain ∧ D.inspected ω = I' ∧ (ω ∈ D.failure ↔ f = true)} := by
  intro D k I' f b F
  let A := (o k).accept z E cP C
  let B := {ω | D.inspected ω = I' ∧ (ω ∈ D.failure ↔ f = true)}
  let : MeasurableSpace (Sample d m) := info g (n+1) (liveAccess g (j+1) (b.live \ F) b.pending)
  have he : b.space ≤ (inferInstance : MeasurableSpace (Sample d m)) := clear_known _ _ _ _ _ _
  have ha : MeasurableSet A := he _ ((o k).accept_known z E cP C hg hC)
  have hb : MeasurableSet b.domain := he _ b.retained
  have hsub : A ⊆ b.domain := (o k).accept_sub z E cP C
  have hsuccess : MeasurableSet (A ∩ B) := by
    by_cases hn : A.Nonempty
    · let u : Chosen o z E cP C := ⟨k,hn⟩
      convert ha.inter (h u I' f) using 1
      ext ω
      by_cases hw : ω ∈ A
      · have hu : ω ∈ D.domain u := hw
        simp only [Set.mem_inter_iff,B,Set.mem_ofPred_eq,D.on_branch hu,D.failure_on hu]
        rfl
      · simp [hw]
    · rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.empty_inter]
      exact MeasurableSet.empty
  have hskip : MeasurableSet ((b.domain \ A) ∩ B) := by
    have hc : MeasurableSet {_ω : Sample d m | (∅ : Sites d m) = I' ∧ (False ↔ f = true)} := by
      by_cases hh : (∅ : Sites d m) = I' ∧ (False ↔ f = true) <;> simp [hh]
    convert (hb.diff ha).inter hc using 1
    ext ω
    by_cases hw : ω ∈ b.domain \ A
    · have hnone : ¬∃ u, ω ∈ D.domain u := by
        rintro ⟨u,hu⟩
        have hu' : ω ∈ (o u.val).accept z E cP C := hu
        have heq : u.val = k :=
          (L.key_eq ((o u.val).accept_sub z E cP C hu')).symm.trans (L.key_eq hw.1)
        rw [heq] at hu'
        exact hw.2 hu'
      have hn : ω ∉ D.failure := fun ⟨u,hu,_⟩ => hnone ⟨u,hu⟩
      simp only [Set.mem_inter_iff,B,Set.mem_ofPred_eq,D.off_branch hnone,hn]
    · simp [hw]
  change MeasurableSet (b.domain ∩ B)
  rw [show b.domain ∩ B = A ∩ B ∪ ((b.domain \ A) ∩ B) from by
    ext ω
    have hs : ω ∈ A → ω ∈ b.domain := fun hw => hsub hw
    simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff]
    tauto]
  exact hsuccess.union hskip

end Anderson.Scheduling.Schedule.Replay.Current
