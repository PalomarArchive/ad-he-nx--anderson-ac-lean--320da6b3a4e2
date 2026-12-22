module

public import General.ConcreteDecayDuring

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Pending coordinates while the chronological clearing lane is
running. The original snapshot stays frozen for the partition. Earlier
rollbacks disable access to their inspected coordinates but cannot
disable a pivot in the inspection radius of a later core. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT
open scoped Classical

variable {d m : ℕ} (J : Journal d m) (R : Record d m)
  (j : ℕ) (ω : Sample d m) (A L : Sites d m)

def pendingAt (n : ℕ) : Sites d m :=
  A ∪ rollback j A L (R.inspect j ω) ((bad J j ω).filter (fun z => atSite j 1 z < n))

theorem pendingAt_mem (n : ℕ) (x : Torus d m) :
    x ∈ pendingAt J R j ω A L n ↔ x ∈ A ∨
      ∃ z ∈ bad J j ω, atSite j 1 z < n ∧ x ∈ footprint j A L (R.inspect j ω) z := by
  rw [pendingAt,Finset.mem_union]
  apply or_congr_right
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp hy
    obtain ⟨hb,hl⟩ := Finset.mem_filter.mp he
    exact ⟨_,hb,hl,Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨hc,rfl⟩,hxy⟩⟩
  · rintro ⟨z,hz,hl,hx⟩
    obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hc,rfl⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr
      ⟨hc,Finset.mem_filter.mpr ⟨hz,hl⟩⟩,hxy⟩

theorem pendingAt_first : pendingAt J R j ω A L 0 = A := by
  ext x
  simp [pendingAt_mem]

theorem pendingAt_last :
    pendingAt J R j ω A L (atSite j 2 (0 : Torus d m)) =
      A ∪ rollback j A L (R.inspect j ω) (bad J j ω) := by
  rw [pendingAt,Finset.filter_true_of_mem]
  exact fun z _ => earlier z _ (Or.inr ⟨rfl,by decide⟩)

theorem pendingAt_mono {n n' : ℕ} (h : n ≤ n') :
    pendingAt J R j ω A L n ⊆ pendingAt J R j ω A L n' := by
  intro x hx
  rw [pendingAt_mem] at hx ⊢
  rcases hx with hx|⟨z,hz,hl,hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨z,hz,hl.trans_le h,hx⟩

theorem pendingAt_next (z : Torus d m) :
    pendingAt J R j ω A L (atSite j 1 z + 1) =
      if z ∈ bad J j ω then
        pendingAt J R j ω A L (atSite j 1 z) ∪ footprint j A L (R.inspect j ω) z
      else pendingAt J R j ω A L (atSite j 1 z) := by
  ext x
  have hold := @pendingAt_mono d m J R j ω A L (atSite j 1 z) _ (Nat.le_succ _)
  constructor
  · intro hx
    rcases (pendingAt_mem J R j ω A L _ x).mp hx with ha|⟨y,hy,hl,hxy⟩
    · split <;> simp [pendingAt_mem,ha]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with he|he
    · have hp := (pendingAt_mem J R j ω A L _ x).mpr (Or.inr ⟨y,hy,he,hxy⟩)
      split
      · exact Finset.mem_union_left _ hp
      · exact hp
    · have he' : y = z := (Prod.mk.inj ((decode d m).symm.injective he)).2
      subst y
      rw [ite_eq_left hy]
      exact Finset.mem_union_right _ hxy
  · split
    · rename_i hz
      intro hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact hold hx
      · exact (pendingAt_mem J R j ω A L _ x).mpr (Or.inr ⟨z,hz,Nat.lt_succ_self _,hx⟩)
    · exact fun hx => hold hx

theorem known_pendingAt {L A : Sample d m → Sites d m}
    (hL : Known L) (hA : Known A) (n : ℕ) :
    Known (fun ω => pendingAt J R j ω (A ω) (L ω) n) := by
  have hk := (hA.pair hL).pair ((known_inspections R j).pair (known_bad J j))
  exact hk.apply (fun x => x.1.1 ∪ rollback j x.1.1 x.1.2 x.2.1
    (x.2.2.filter (fun y => atSite j 1 y < n)))

theorem pendingAt_disjoint (hj : 1 ≤ j) (z : Torus d m) :
    Disjoint (footprint j A L (R.inspect j ω) z \ A)
      (pendingAt J R j ω A L (atSite j 1 z)) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hp
  obtain ⟨hx,ha⟩ := Finset.mem_sdiff.mp hx
  rcases (pendingAt_mem J R j ω A L _ x).mp hp with h|⟨y,_,hl,hxy⟩
  · exact ha h
  · have hne : z ≠ y := fun e => (ne_of_lt hl) (congrArg (atSite j 1) e.symm)
    exact Finset.disjoint_left.mp (footprint_disjoint j A L _ hj hne) hx hxy

variable {j A L} {M : Inspections d m} {F U : Sites d m} {B : Finset U} {t : ℝ} {z : Torus d m}

theorem Prefix.fresh (p : Prefix A L M F z j U B t) (hj : 1 ≤ j)
    (x : U) (ha : x.val ∉ A)
    (hnear : S6.distanceToCore (physicalDist U) B x < inspectionRadius j / 2) :
    x.val ∉ pendingAt J R j ω A L (atSite j 1 z) := by
  intro hp
  rcases (pendingAt_mem J R j ω A L _ _).mp hp with h|⟨y,_,hl,hxy⟩
  · exact ha h
  have hne : z ≠ y := fun e => (ne_of_lt hl) (congrArg (atSite j 1) e.symm)
  obtain ⟨b,hb,hbx⟩ := close_to_core p.nonempty _ hnear
  obtain ⟨hc,he⟩ := Finset.mem_filter.mp ((p.chosen b).mp hb)
  have hy : x.val ∈ patch j A L (R.inspect j ω) ∅ y := by simpa [patch,Metric.footprint] using hxy
  have hh := separate_points j A hne (u := x.val) ⟨b.val,hc,he,hbx⟩
    (near j A L _ _ hy)
  rw [physicalDistance,SimpleGraph.dist_self,Nat.cast_zero] at hh
  linarith [separated_strict j hj]

end Anderson.Scheduling.Schedule.Replay.Metric
