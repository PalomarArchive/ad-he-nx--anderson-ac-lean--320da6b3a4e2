module

public import General.ConcreteDecayCommit

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Agreement of a serialized trial outcome with the wave reconstructed
from the journal. The identity includes the rollback case. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {d m j : ℕ} {t : ℝ} {U A L F : Sites d m}
  {B : Finset U} {r : Ω → U → ℂ} {g0 : Ω → Matrix U U ℂ}
  {order : U ≃ Fin (Fintype.card U)} {M : Inspections d m} {z : Torus d m}
  (q : S6.StoppedTrial (Ω := Ω) B t r g0 order) (ω : Ω)

def recordEdits (M : Inspections d m) (z : Torus d m) : Inspections d m :=
  Function.update M z (edits q (q.stop ω) ω)

def afterTrial (F : Sites d m) (z : Torus d m) : Sites d m :=
  if q.outcome ω = .done then F.erase z else F

def trialGroup : Sites d m :=
  B.map (Function.Embedding.subtype _) ∪ edits q (q.stop ω) ω

def Located (j : ℕ) : Prop :=
  ∀ k < q.stop ω, S6.distanceToCore (physicalDist U) B (q.pivot k ω) < inspectionRadius j / 2

theorem Prefix.edits_external (p : Prefix A L M F z j U B t)
    (hu : U ⊆ L) (hloc : Located q ω j) :
    edits q (q.stop ω) ω ⊆ L \ A := by
  intro x hx
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
  have h := Finset.mem_range.mp hk
  obtain ⟨_,he,_⟩ := q.heat k ω h
  exact Finset.mem_sdiff.mpr ⟨hu (q.pivot k ω).property,p.external _ he (hloc k h)⟩

theorem Prefix.footprint (p : Prefix A L M F z j U B t)
    (hj : 1 ≤ j) (ha : A ⊆ L) (hz : z ∈ F) (hu : U = L \ removed j A L M F)
    (hloc : Located q ω j) :
    Metric.footprint j A L (recordEdits q ω M z) z = trialGroup q ω := by
  have hsub : U ⊆ L := by rw [hu]; exact Finset.sdiff_subset
  have hb := p.full_core hj ha hz hu
  have hx := p.edits_external q ω hsub hloc
  ext x
  rw [mem_footprint,trialGroup,Finset.mem_union,← hb,recordEdits,Function.update_self]
  refine or_congr_right ⟨fun h => h.1,fun h => ⟨h,hx h,?_⟩⟩
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨b,hb',hnear⟩ := close_to_core p.nonempty _ (hloc k (Finset.mem_range.mp hk))
  exact ⟨b.val,(p.chosen b).mp hb',hnear⟩

theorem log_stable (hj : 1 ≤ j) (hz : z ∈ F) :
    removed j A L (recordEdits q ω M z) F = removed j A L M F := by
  apply removed_congr j A L _ F hj
  intro a ha
  have hne : a ≠ z := fun e => ha (e.symm ▸ hz)
  exact Function.update_of_ne hne _ _

/-- Only the inspected exterior and the actual core enter the terminal
Schur block. The equality holds for all log values of the other branches. -/
theorem Prefix.committed_exact (p : Prefix A L M F z j U B t)
    (hj : 1 ≤ j) (ha : A ⊆ L) (hz : z ∈ F) (hu : U = L \ removed j A L M F)
    (hloc : Located q ω j) :
    removed j A L (recordEdits q ω M z) (afterTrial q ω F z) =
      removed j A L M F ∪ (if q.outcome ω = .done then trialGroup q ω else ∅) := by
  by_cases h : q.outcome ω = .done
  · rw [afterTrial,ite_eq_left h,ite_eq_left h,removed_erase j A L _ F hj,
      log_stable q ω hj hz,p.footprint q ω hj ha hz hu hloc]
  · rw [afterTrial,ite_eq_right h,ite_eq_right h,Finset.union_empty,log_stable q ω hj hz]

theorem Prefix.live_exact (p : Prefix A L M F z j U B t)
    (hj : 1 ≤ j) (ha : A ⊆ L) (hz : z ∈ F) (hu : U = L \ removed j A L M F)
    (hloc : Located q ω j) :
    L \ removed j A L (recordEdits q ω M z) (afterTrial q ω F z) =
      U \ (if q.outcome ω = .done then trialGroup q ω else ∅) := by
  rw [p.committed_exact q ω hj ha hz hu hloc,Finset.sdiff_union_distrib,← hu]
  ext x
  have hs : U ⊆ L := by rw [hu]; exact Finset.sdiff_subset
  simp only [Finset.mem_inter,Finset.mem_sdiff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs h.1,h.2⟩⟩

theorem Prefix.next_count (p : Prefix A L M F z j U B t) :
    ∀ c ∉ afterTrial q ω F z, (recordEdits q ω M z c).card ≤ heatLimit t := by
  intro c hc
  by_cases he : c = z
  · subst c
    rw [recordEdits,Function.update_self]
    exact edits_size q _ ω le_rfl
  · rw [recordEdits,Function.update_of_ne he]
    apply p.size
    intro h
    apply hc
    unfold afterTrial
    split
    · exact Finset.mem_erase.mpr ⟨he,h⟩
    · exact h

end Anderson.Scheduling.Schedule.Replay.Metric
