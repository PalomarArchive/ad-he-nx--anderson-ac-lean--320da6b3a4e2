module

public import General.ConcreteContinuationAfter
public import General.ClearLane

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Split each entry piece by the inspected set and the single failure
bit. Only nonempty pieces are retained, so the live set of every new
piece inherits the deterministic lower cardinality bound. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set Function AndersonAC.S78 Script
open scoped Classical

variable {P : Law} {d m j : ℕ} {g S : ℝ} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g} {X Y : Script d m g}
  {z : Torus d m} {L : Pieces d m (j+1) (atSite (j+1) 1 z) g}

set_option maxHeartbeats 1400000 in
theorem Current.after_trial (h : Current W T U X j L)
    (hX : X.Keeps Y (atSite (j+1) 1 z)) (D : Trials d m (level g (j+1) m))
    (he : Y.J.event ((j+1,1),z) = D.failure) (ht : Y.D (j+1) z = D)
    (hd : 2 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hk : d ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (hj : startDepth g ≤ j) (hjm : j < m)
    (o : ∀ k, Origin W T U X j (L.cell k))
    (hread : ∀ k I (f : Bool),
      let b := L.cell k
      let F := Metric.footprint (j+1) (o k).marked (o k).old (fun _ => I) z
      MeasurableSet[info g (atSite (j+1) 1 z+1) (liveAccess g (j+1) (b.live \ F) b.pending)]
        {ω | ω ∈ b.domain ∧ D.inspected ω = I ∧ (ω ∈ D.failure ↔ f = true)}) :
    ∃ M : Pieces d m (j+1) (atSite (j+1) 1 z+1) g, Current W T U Y j M := by
  let n := atSite (j+1) 1 z
  let K := L.Key × Sites d m × Bool
  let F (v : K) := Metric.footprint (j+1) (o v.1).marked (o v.1).old (fun _ => v.2.1) z
  let E (v : K) := {ω | ω ∈ (L.cell v.1).domain ∧ D.inspected ω = v.2.1 ∧
    (ω ∈ D.failure ↔ v.2.2 = true)}
  have ha : laneStart d m (j+1) 1 ≤ n := (lane_bounds _ _ z).1
  have hb : n ≤ laneEnd d m (j+1) 1 := (lane_bounds _ _ z).2.le
  have h₀ := (lane_succ (j+1)).1.le.trans ha
  have h₁ := (beforeOrdinary j).trans ((lane_le _ _).trans h₀)
  have he' : Y.J.event (decode d m n) = D.failure := by
    rw [show decode d m n = ((j+1,1),z) from (decode d m).apply_symm_apply _]
    exact he
  have hstep (v : K) (ω) (hv : ω ∈ E v) :
      partialState W T U Y.J Y.R j (n+1) ω =
        clearStep W g ω ((L.cell v.1).state ω) (F v) (v.2.2 = true) := by
    obtain ⟨hω,hI,hf⟩ := hv
    obtain ⟨hl,_,hp⟩ := (o v.1).exactOn ω hω
    have hi : Y.R.inspect (j+1) ω z = v.2.1 := by
      change (Y.D (j+1) z).inspected ω = _
      rw [ht,hI]
    have hbad : z ∈ bad Y.J (j+1) ω ↔ v.2.2 = true := by
      simpa only [bad,Finset.mem_filter,Finset.mem_univ,true_and,he] using hf
    have hsnap : Metric.snapshot W T U Y.J Y.R j ω = (o v.1).marked :=
      (congrArg Potential.pending (congrFun (hX.same_interim W T U h₀) ω)).trans hp
    have hlive : (states W T U Y.J Y.R j ω).live = (o v.1).old :=
      (congrArg Potential.live (congrFun (hX.same_play W T U h₁) ω)).trans hl
    unfold n
    rw [partial_next,hX.same_partial W T U hd hg hk hm hj hjm ha hb,
      h.desc v.1 ω hω,hsnap,hlive,hi,propext hbad]
  let Key := {v : K // (E v).Nonempty}
  have inhab (v : Key) : Nonempty ↥(clearLive (L.cell v.val.1).live (F v.val) (v.val.2.2 = true)) := by
    obtain ⟨ω,hω⟩ := v.property
    have hu := partial_nonempty W T U Y.J Y.R hd hg hs hk hm hj hjm ω (n+1)
    rw [hstep _ _ hω,clear_live] at hu
    exact hu
  let cell (v : Key) := (L.cell v.val.1).after W (F v.val) (v.val.2.2 = true) (E v.val)
    (hread v.val.1 v.val.2.1 v.val.2.2) (inhab v)
  have hdis : Pairwise (Disjoint on (fun v => (cell v).domain)) := by
    intro v w hne
    refine Set.disjoint_left.mpr fun ω hv hw => hne (Subtype.ext ?_)
    change ω ∈ E v.val at hv
    change ω ∈ E w.val at hw
    refine Prod.ext ((L.key_eq hv.1).symm.trans (L.key_eq hw.1))
      (Prod.ext (hv.2.1.symm.trans hw.2.1) ?_)
    exact Bool.eq_iff_iff.mpr (hv.2.2.symm.trans hw.2.2)
  have hcov (ω) : ∃ v, ω ∈ (cell v).domain := by
    let v : K := (L.key ω,D.inspected ω,decide (ω ∈ D.failure))
    have hv : ω ∈ E v := ⟨L.mem ω,rfl,by simp [v]⟩
    exact ⟨⟨v,ω,hv⟩,hv⟩
  refine ⟨{Key := Key,cell := cell,separate := hdis,covers := hcov},?_,?_,?_⟩
  · intro v ω hv
    exact (hstep v.val ω hv).trans ((L.cell v.val.1).after_state W (F v.val) (v.val.2.2 = true) (E v.val) (hread v.val.1 v.val.2.1 v.val.2.2) (inhab v) ω).symm
  · intro v
    refine (L.cell v.val.1).after_remembers W (F v.val) (v.val.2.2 = true) (E v.val) (hread v.val.1 v.val.2.1 v.val.2.2) (inhab v) (fun _ h => h.1)
      (hX.remembers h.past v.val.1) ?_
    intro ω hω
    rw [he']
    exact hω.2.2
  · intro v
    exact (o v.val.1).transport hX ha (fun _ h => h.1)
      ((L.cell v.val.1).after_le W (F v.val) (v.val.2.2 = true) (E v.val) (hread v.val.1 v.val.2.1 v.val.2.2) (inhab v))

end Anderson.Scheduling.Schedule.Replay
