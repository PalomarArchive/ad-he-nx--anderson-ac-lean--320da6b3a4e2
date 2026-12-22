module

public import General.ClearScale
public import General.ConcreteLayoutAdapted
public import General.ConcreteTraceIndividual
public import General.ConcreteDecayObserved

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A genuine stopped trial on one fixed branch. The current matrix and
the reference are extended by constants off the branch. The choice of
the extension point affects neither the on-branch data nor the location
of any queried site. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC S78
open scoped Classical
set_option maxHeartbeats 2000000

variable {P : Law} {d m j n : ℕ} {S g E C cP : ℝ} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g} {X : Script d m g}
  {z : Torus d m} {b : Piece d m (j+1) n g} {o : Origin W T U X j b}

structure Individual.Certified (D : Individual o z E C) (cP : ℝ) : Prop where
  entry : TrialEntry W T U X.J X.R D.q (o.accept z E cP C) n z cP C
  heat : HeatStart (level g (j+1) m) heatLag D.r D.G
  physical : ∀ ω ∈ o.accept z E cP C, D.r ω = o.a E C ω ∧
    D.G ω = S6.activeInverse (o.M E ω) (level g (j+1) m) (o.a E C ω) ∧ Metric.Located D.q ω (j+1)
  visible : ∀ I (f : Bool),
    let F := Metric.footprint (j+1) o.marked o.old (fun _ => I) z
    MeasurableSet[info g (n+1) (liveAccess g (j+1) (b.live \ F) b.pending)]
      {ω | Metric.edits D.q (D.q.stop ω) ω = I ∧ (D.q.outcome ω = .fail ↔ f = true)}

theorem Origin.individual (p : Parameters W T U) (hp : Eligible p)
    (hj : startDepth g ≤ j)
    {b : Piece d m (j+1) (atSite (j+1) 1 z) g} (o : Origin W T U X j b)
    (h : (o.accept z p.E p.cP p.C).Nonempty)
    (hd : ∀ ω ∈ b.domain, partialState W T U X.J X.R j (atSite (j+1) 1 z) ω = b.state ω)
    (hJ : b.remembers X.J) :
    ∃ D : Individual o z p.E p.C, D.Certified p.cP := by
  obtain ⟨ω₀,hω⟩ := h
  have hw := hω.1
  have hg := hω.2.1
  have he := o.exactOn ω₀ hw
  have ha := he.2.2.symm
  have hu : b.live = (partialState W T U X.J X.R j (atSite (j+1) 1 z) ω₀).live :=
    (congrArg Potential.live (hd _ hw)).symm
  have hpend : b.pending = (partialState W T U X.J X.R j (atSite (j+1) 1 z) ω₀).pending :=
    (congrArg Potential.pending (hd _ hw)).symm
  have hB : (o.B z).Nonempty :=
    Metric.chosenCore_nonempty W T U X.J X.R ω₀ j z (by linarith [p.hm]) ha hu hg
  have hcount := trialRecord_count X.D X.replaceAt X.J ω₀
  obtain ⟨hprefix,hfresh⟩ := Metric.partial_prefix W T U X.J X.R ω₀ j z
    hcount ha hu hpend hB (o.B_chosen z) hj
  have hknown := o.accept_known z p.E p.cP p.C p.hg p.large
  have hpast (l) (hl : l < atSite (j+1) 1 z) :
      MeasurableSet[b.space] (o.accept z p.E p.cP p.C ∩ X.J.event (decode d m l)) := by
    have hh := hknown.inter (hJ l hl)
    rw [← inter_assoc,Set.inter_eq_self_of_subset_left (o.accept_sub _ _ _ _)] at hh
    exact hh
  let w := hp.window hj (Metric.group_scheduled hg)
  let B : Rescue.Branch b.live b.pending g p.cP p.C j (atSite (j+1) 1 z) heatLag :=
    Rescue.frozen (o.B z) (o.accept z p.E p.cP p.C) ω₀ (o.a p.E p.C) (o.M p.E)
      (o.a_known p.E p.hg p.large) (o.M_known p.E)
      (fun ω _ => heatMatrix_symm _ _ _) (fun ω _ => heatMatrix_hops _ _ _)
      (fun _ h => h.2.2) hω hknown
  let : Nonempty ↥b.live := b.inhabited
  obtain ⟨q,hq⟩ := (B.input W w).construct
  obtain ⟨hentry,hheat,hloc⟩ := B.ready W T U X.J X.R w ω₀ hω hcount ha
    hprefix hfresh hknown hpast hq
  let D : Individual o z p.E p.C :=
    ⟨B.a,fun ω => S6.activeInverse (B.M ω) (level g (j+1) m) (B.a ω),B.order,q⟩
  refine ⟨D,hentry,hheat,?_,?_⟩
  · intro ω hω'
    have h₁ : B.a ω = o.a p.E p.C ω := freezeAt_eq hω'
    have h₂ : B.M ω = o.M p.E ω := freezeAt_eq hω'
    refine ⟨h₁,?_,hloc ω⟩
    change S6.activeInverse (B.M ω) _ (B.a ω) = _
    rw [h₁,h₂]
  · intro I f F
    by_cases hI : I ⊆ F
    · exact B.observed W w hq I F hI f
    have hL : b.live ⊆ (states W T U X.J X.R j ω₀).live := by
      rw [hu]
      exact Metric.current_sub W T U _ _ _ _ _
    have hfalse (ω : Sample d m) (heq : Metric.edits q (q.stop ω) ω = I) : False := by
      have hh := hprefix.edits_footprint q ω hL (hloc ω)
        (M' := fun _ => I) heq.symm
      rw [he.1] at hh
      exact hI (Finset.Subset.trans (show I ⊆ Metric.edits q (q.stop ω) ω from by rw [heq]) hh)
    have hempty : {ω | Metric.edits D.q (D.q.stop ω) ω = I ∧
        (D.q.outcome ω = .fail ↔ f = true)} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun ω h => hfalse ω h.1)
    rw [hempty]
    exact @MeasurableSet.empty _ (info g (atSite (j+1) 1 z + 1) (liveAccess g (j+1) (b.live \ F) b.pending))

end Anderson.Scheduling.Schedule.Replay
