module

public import General.ClearOne
public import General.ConcreteTraceEligible
public import General.ConcreteContinuationReadback
public import General.ConcreteContinuationCurrent

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
One clearing address. Where the core is absent or the initial bounds
fail we make no trial. The latter case cannot occur on a successful
physical prefix that needs the trial. A late unscheduled scale has
no eligible branches at all, so its journal is empty.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC S78 Script
open scoped Classical
set_option maxHeartbeats 2000000

variable {P : Law} {d m j : ℕ} {S g : ℝ} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g}
  {X : Script d m g} {z : Torus d m} {L : Pieces d m (j+1) (atSite (j+1) 1 z) g}

theorem Current.certify (p : Parameters W T U) (hp : Eligible p)
    (hj : startDepth g ≤ j) (hjm : j < m) (h : Current W T U X j L)
    (o : ∀ k, Origin W T U X j (L.cell k))
    (I : ∀ k : Current.Chosen o z p.E p.cP p.C, Individual (o k.val) z p.E p.C)
    (hI : ∀ k, (I k).Certified p.cP) :
    ∃ (Y : Script d m g) (M : Pieces d m (j+1) (atSite (j+1) 1 z + 1) g),
      X.Keeps Y (atSite (j+1) 1 z) ∧ Current W T U Y j M ∧
      ∀ Z, Y.Keeps Z (atSite (j+1) 1 z + 1) →
        p.valid Z (atSite (j+1) 1 z) ∧ Script.Agrees W T U Z p.E p.cP p.C j z := by
  let D := trials o z p.E p.cP p.C I p.hg p.large
  let Y := X.writeTrial j z D
  have he := X.writeTrial_keeps j z D
  have h₀ : atSite (j+1) 1 z < atSite (j+1) 1 z + 1 := Nat.lt_succ_self _
  obtain ⟨hevent,ht⟩ := trial_written (X := X) (D := D) (Keeps.refl Y _) h₀
  obtain ⟨M,hM⟩ := h.after_trial he D hevent ht p.hd p.hg (by linarith [p.hs])
    p.hk p.hm hj hjm o (hread o z p.E p.cP p.C I p.hg p.large (fun k => (hI k).visible))
  have hentry : Entries W T U X j z D p.c p.K p.qlag := by
    rw [hp.rate,hp.bound,hp.lag]
    exact fun k _ => ⟨(hI k).entry,(hI k).heat⟩
  have hs : Selection W T U X j z D p.E p.cP p.C :=
    h.selection (by omega) o I p.hg p.large (fun k => (hI k).physical)
  refine ⟨Y,M,he,hM,fun Z hZ => ⟨?_,hs.agrees hentry hZ h₀⟩⟩
  by_cases hu : 2*(j+1) ≤ m
  · exact hentry.valid p hj hu hZ h₀
  · refine Or.inl (Z.J.empty_cells W _ ?_)
    rw [atSite,Equiv.apply_symm_apply,(trial_written (X := X) (D := D) hZ h₀).1]
    apply Set.eq_empty_of_forall_notMem
    rintro ω ⟨k,hk,_⟩
    change ω ∈ (o k.val).accept z p.E p.cP p.C at hk
    exact hu (Metric.group_scheduled hk.2.1)

theorem every_trial : SingleTrial := by
  intro P d m g S W T U p hp j hj hjm z X L h
  let o := fun k => Classical.choice (h.source k)
  have hc : ∀ k : Current.Chosen o z p.E p.cP p.C,
      ∃ I : Individual (o k.val) z p.E p.C, I.Certified p.cP :=
    fun k => Origin.individual p hp hj (o k.val) k.property (h.desc k.val) (h.past k.val)
  choose I hI using hc
  exact h.certify p hp hj hjm o I hI

end Anderson.Scheduling.Schedule.Replay
