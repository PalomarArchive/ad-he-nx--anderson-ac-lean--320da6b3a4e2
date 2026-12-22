module

public import General.ConcreteContinuationPartial

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Geometry at the representative of a clearing branch. The current
active set contains the entire scheduled core, earlier rollbacks never
touch a possible pivot, and the footprint of the realized trial consists
exactly of that core and its pivots. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT
open scoped Classical

variable {P : Law} {d m j : ℕ} {g H t : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (V : Anchors d m g)
variable (J : Journal d m) (R : Record d m) (ω : Sample d m)
variable {U A A' L F : Sites d m} {M : Inspections d m} {B : Finset U} {z : Torus d m}

theorem group_scheduled (h : (group (j+1) A z).Nonempty) : 2*(j+1) ≤ m := by
  obtain ⟨x,hx⟩ := h
  have hc := (Finset.mem_filter.mp hx).1
  by_cases hs : clearingScheduled (j+1) m
  · unfold clearingScheduled at hs
    omega
  · simp [core,hs] at hc

def chosenCore (j : ℕ) (A U : Sites d m) (z : Torus d m) : Finset U :=
  Finset.univ.filter fun x => x.val ∈ group j A z

@[simp] theorem mem_chosenCore (x : U) :
    x ∈ chosenCore j A U z ↔ x.val ∈ group j A z := by simp [chosenCore]

theorem chosenCore_nonempty (j : ℕ) (z : Torus d m) (hm : startDepth g ≤ m)
    (hA : A = (middle W V J R j ω (states W T V J R j ω)).pending)
    (hU : U = (partialState W T V J R j (atSite (j+1) 1 z) ω).live)
    (hgroup : (group (j+1) A z).Nonempty) :
    (chosenCore (j+1) A U z).Nonempty := by
  obtain ⟨x,hx⟩ := hgroup
  have hu : x ∈ U := by
    rw [hU]
    rw [hA] at hx
    exact unvisited_core J R (j+1) ω _ _ (by omega) (snapshot_sub W T V J R hm j ω) z hx
  exact ⟨⟨x,hu⟩, (mem_chosenCore _).mpr hx⟩

theorem partial_prefix (j : ℕ) (z : Torus d m) (hc : CountBound J R g ω)
    (hA : A = (middle W V J R j ω (states W T V J R j ω)).pending)
    (hU : U = (partialState W T V J R j (atSite (j+1) 1 z) ω).live)
    (hp : A' = (partialState W T V J R j (atSite (j+1) 1 z) ω).pending)
    (hB : B.Nonempty) (hchoose : ∀ b : U, b ∈ B ↔ b.val ∈ group (j+1) A z)
    (hj : startDepth g ≤ j) :
    Prefix A (states W T V J R j ω).live (R.inspect (j+1) ω)
      (blocked J (j+1) ω (atSite (j+1) 1 z)) z (j+1) U B (level g (j+1) m) ∧
    (∀ x : U, x.val ∉ A →
      S6.distanceToCore (physicalDist U) B x < inspectionRadius (j+1)/2 → x.val ∉ A') := by
  have hs : 2*(j+1) ≤ m := by
    obtain ⟨b,hb⟩ := hB
    exact group_scheduled ⟨b.val,(hchoose b).mp hb⟩
  subst A
  have p : Prefix (snapshot W T V J R j ω) (states W T V J R j ω).live (R.inspect (j+1) ω)
      (blocked J (j+1) ω (atSite (j+1) 1 z)) z (j+1) U B (level g (j+1) m) :=
    prefix_of_mask (own_time J _ ω z) hU hB hchoose
      (fun c h => hc _ (by omega) (by omega) c (fun he => h (Finset.mem_union_left _ he)))
  refine ⟨p,?_⟩
  intro x ha hn hx
  rw [hp] at hx
  exact p.fresh J R ω (by omega) x ha hn (Finset.mem_inter.mp hx).1

variable {Ω : Type} [MeasurableSpace Ω] {r : Ω → U → ℂ}
  {G : Ω → Matrix U U ℂ} {order : U ≃ Fin (Fintype.card U)}

theorem Prefix.edits_footprint (p : Prefix A L M F z j U B t)
    (q : S6.StoppedTrial B t r G order) (ω : Ω)
    (hL : U ⊆ L) (hloc : Located q ω j) {M' : Inspections d m}
    (hrecord : M' z = edits q (q.stop ω) ω) :
    edits q (q.stop ω) ω ⊆ Metric.footprint j A L M' z := by
  intro x hx
  have hext := p.edits_external q ω hL hloc hx
  refine (mem_footprint j A L M' x z).mpr (Or.inr ⟨hrecord.symm ▸ hx,hext,?_⟩)
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,hbx⟩ := close_to_core p.nonempty _ (hloc k (Finset.mem_range.mp hk))
  exact ⟨b.val,(p.chosen b).mp hb,hbx⟩

theorem Prefix.pivot_footprint (p : Prefix A L M F z j U B t)
    (q : S6.StoppedTrial B t r G order) (ω : Ω)
    (hL : U ⊆ L) (hloc : Located q ω j) {M' : Inspections d m}
    (hrecord : M' z = edits q (q.stop ω) ω) (k : ℕ) (hk : k < q.stop ω) :
    (q.pivot k ω).val ∈ Metric.footprint j A L M' z ∧ (q.pivot k ω).val ∉ A := by
  have he : (q.pivot k ω).val ∈ edits q (q.stop ω) ω :=
    Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
  exact ⟨p.edits_footprint q ω hL hloc hrecord he,
    (Finset.mem_sdiff.mp (p.edits_external q ω hL hloc he)).2⟩

end Anderson.Scheduling.Schedule.Replay.Metric
