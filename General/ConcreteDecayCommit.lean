module

public import General.ConcreteDecayClearing

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Exact bookkeeping for serializing a frozen clearing wave. Components
have disjoint footprints, even including unsuccessful inspections.
An accepted trial removes precisely its own core and its heat pivots.
An unsuccessful trial leaves the previously committed live set unchanged. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT
open scoped Classical
variable {d m j : ℕ} (j : ℕ) (A L : Sites d m) (M : Inspections d m) (F : Sites d m)

def footprint (z : Torus d m) : Sites d m :=
  (group j A z).biUnion (foot j A L M)

theorem mem_footprint (x z : Torus d m) :
    x ∈ footprint j A L M z ↔ x ∈ group j A z ∨
      x ∈ M z ∧ x ∈ L \ A ∧ ∃ y ∈ group j A z, physicalDistance d m y x ≤ inspectionRadius j := by
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp hxy with rfl|he
    · exact Or.inl hy
    obtain ⟨hs,ha⟩ := Finset.mem_inter.mp he
    obtain ⟨hb,hm⟩ := Finset.mem_inter.mp hs
    rw [(Finset.mem_filter.mp hy).2] at hm
    exact Or.inr ⟨hm,ha,y,hy,(mem_ball j).mp hb⟩
  · rintro (hg|⟨hm,ha,y,hy,hb⟩)
    · exact Finset.mem_biUnion.mpr ⟨x,hg,Finset.mem_insert_self _ _⟩
    rw [← (Finset.mem_filter.mp hy).2] at hm
    exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_insert.mpr
      (Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(mem_ball j).mpr hb,hm⟩,ha⟩))⟩

theorem footprint_congr {M' : Inspections d m} {z : Torus d m}
    (h : M z = M' z) : footprint j A L M z = footprint j A L M' z := by
  ext x
  rw [mem_footprint,mem_footprint,h]

theorem separated_strict (hj : 1 ≤ j) :
    2 * inspectionRadius j < separationRadius j := by
  have hh : (4:ℝ)^(4*j+1) ≤ 4^(8*j) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hh
  unfold inspectionRadius separationRadius
  linarith [show 0 < (4:ℝ)^(4*j) by positivity]

theorem footprint_disjoint (hj : 1 ≤ j) {z z' : Torus d m} (hne : z ≠ z') :
    Disjoint (footprint j A L M z) (footprint j A L M z') := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hx'
  have hu : x ∈ patch j A L M ∅ z := by simpa [patch,footprint] using hx
  have hv : x ∈ patch j A L M ∅ z' := by simpa [patch,footprint] using hx'
  have h := separated j A L M ∅ z z' hne x hu x hv
  rw [physicalDistance,SimpleGraph.dist_self,Nat.cast_zero] at h
  linarith [separated_strict j hj]

theorem mem_removed (hj : 1 ≤ j) (x : Torus d m) :
    x ∈ removed j A L M F ↔ ∃ z ∉ F, x ∈ footprint j A L M z := by
  constructor
  · intro hx
    obtain ⟨hw,hf⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hw
    refine ⟨centre A j y,fun h => hf ?_,Finset.mem_biUnion.mpr
      ⟨y,Finset.mem_filter.mpr ⟨hy,rfl⟩,hxy⟩⟩
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,h⟩,hxy⟩
  · rintro ⟨z,hz,hx⟩
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨y,(Finset.mem_filter.mp hy).1,hxy⟩
    · intro hf
      obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨hc,he⟩ := Finset.mem_filter.mp hy
      have hne : z ≠ centre A j y := fun h => hz (h.symm ▸ he)
      exact Finset.disjoint_left.mp (footprint_disjoint j A L M hj hne) hx
        (Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨hc,rfl⟩,hxy⟩)

theorem failed_disjoint (hj : 1 ≤ j) {z : Torus d m} (hz : z ∈ F) :
    Disjoint (footprint j A L M z) (removed j A L M F) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hr
  obtain ⟨z',hz',hx'⟩ := (mem_removed j A L M F hj x).mp hr
  have hne : z ≠ z' := fun h => hz' (h ▸ hz)
  exact Finset.disjoint_left.mp (footprint_disjoint j A L M hj hne) hx hx'

/-- The mask alone determines which components commit. The logs of the
other components can be updated while their trials run. -/
theorem removed_congr (hj : 1 ≤ j) {M' : Inspections d m} (h : ∀ z ∉ F, M z = M' z) :
    removed j A L M F = removed j A L M' F := by
  ext x
  rw [mem_removed j A L M F hj,mem_removed j A L M' F hj]
  exact ⟨fun ⟨z,hz,hx⟩ => ⟨z,hz,(footprint_congr j A L M (h z hz)) ▸ hx⟩,
    fun ⟨z,hz,hx⟩ => ⟨z,hz,(footprint_congr j A L M (h z hz)).symm ▸ hx⟩⟩

theorem removed_erase (hj : 1 ≤ j) (z : Torus d m) :
    removed j A L M (F.erase z) = removed j A L M F ∪ footprint j A L M z := by
  ext x
  rw [mem_removed j A L M _ hj,Finset.mem_union,mem_removed j A L M F hj]
  constructor
  · rintro ⟨a,ha,hx⟩
    by_cases h : a = z
    · subst a; exact Or.inr hx
    · exact Or.inl ⟨a,fun e => ha (Finset.mem_erase.mpr ⟨h,e⟩),hx⟩
  · rintro (⟨a,ha,hx⟩|hx)
    · exact ⟨a,fun e => ha (Finset.mem_erase.mp e).2,hx⟩
    · exact ⟨z,Finset.notMem_erase _ _,hx⟩

variable {j A L M F} {U : Sites d m} {z : Torus d m} {B : Finset U} {t : ℝ}

theorem Prefix.full_core (p : Prefix A L M F z j U B t)
    (hj : 1 ≤ j) (ha : A ⊆ L) (hz : z ∈ F) (hu : U = L \ removed j A L M F) :
    group j A z = B.map (Function.Embedding.subtype _) := by
  ext x
  constructor
  · intro hx
    have hl := ha (core_sub A j (Finset.mem_filter.mp hx).1)
    have hne : x ∉ removed j A L M F :=
      Finset.disjoint_left.mp (failed_disjoint j A L M F hj hz)
        ((mem_footprint j A L M x z).mpr (Or.inl hx))
    let i : U := ⟨x,by rw [hu]; exact Finset.mem_sdiff.mpr ⟨hl,hne⟩⟩
    exact Finset.mem_map.mpr ⟨i,(p.chosen i).mpr hx,rfl⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    exact (p.chosen a).mp ha

end Anderson.Scheduling.Schedule.Replay.Metric
