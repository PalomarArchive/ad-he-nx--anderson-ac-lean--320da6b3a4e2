module

public import General.ConcreteDecayHaloScale

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The halo estimate in the committed assembly uses only the separated
anchors of this one wave. To invoke the lattice packing estimate we give
it a one-stage trace with singleton cores and no edits. It is not used
to estimate the terminal metric, which also includes preliminary deletions. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT
open scoped Classical

variable {d m j : ℕ} {u : ℝ} {A : Sites d m} {z : Torus d m}

theorem anchor_in_group (h : (group j A z).Nonempty) : z ∈ group j A z := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨hc,he⟩ := Finset.mem_filter.mp hx
  have ha := core_sub A j hc
  let a : A := ⟨x,ha⟩
  let S := (Snapshot.members A j a).map (Function.Embedding.subtype _)
  have hn : S.Nonempty := ⟨x,Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,SimpleGraph.Reachable.refl _⟩,rfl⟩⟩
  have hs : z ∈ S := by
    rw [← he,centre,dite_eq_left ha]
    change representative S ∈ S
    rw [representative,dite_eq_left hn]
    exact hn.choose_spec
  obtain ⟨b,hb,he'⟩ := Finset.mem_map.mp hs
  have hh : b.val = z := he'
  have hr : (snapshotGraph d m A (separationRadius j)).Reachable a b := (Finset.mem_filter.mp hb).2
  have hs' := (Snapshot.small_closed A j hr).mp (core_small A j hc)
  refine Finset.mem_filter.mpr ⟨?_,?_⟩
  · rw [← hh]
    unfold core at hc ⊢
    split at hc
    · rename_i h
      rw [ite_eq_left h]
      exact hs'
    · simp at hc
  · conv_lhs => rw [← hh]
    exact (centre_constant hr).symm.trans he

namespace Lane
variable (X : Lane d m)

theorem anchor_core (a : Fin X.length) :
    X.anchor a ∈ group X.j X.A (X.anchor a) :=
  anchor_in_group (X.good a).2

theorem anchor_separated (a b : Fin X.length) (hne : a ≠ b) :
    separationRadius X.j < physicalDistance d m (X.anchor a) (X.anchor b) := by
  by_contra! h
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp (X.anchor_core a)
  obtain ⟨hb,he'⟩ := Finset.mem_filter.mp (X.anchor_core b)
  let x : X.A := ⟨X.anchor a,core_sub X.A X.j ha⟩
  let y : X.A := ⟨X.anchor b,core_sub X.A X.j hb⟩
  have hh := centre_constant (close_connected X.A X.j (x := x) (y := y) h)
  exact hne (X.distinct (he.symm.trans (hh.trans he')))

theorem change_size (hd : 1 ≤ d) (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1) (hm : X.j ≤ m)
    (ht1 : stageScale u X.j m ≤ 1) {C : ℝ} (hC : 5 ≤ C)
    (hb : ∀ z ∉ X.F, (X.M z).card ≤ heatLimit (stageScale u X.j m))
    (a : Fin X.length) :
    ((X.change a).card : ℝ) ≤ C * (heatLimit (stageScale u X.j m) : ℝ) := by
  have hp := patch_size X.j X.A X.L X.M X.F hd hb (X.anchor a)
  rw [patch,ite_eq_right (X.good a).1] at hp
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hp
  unfold cap at hu'
  push_cast at hu'
  have h := heat_dominates (scale_pos hu X.j m) ht1 (scale_interval hu hm).2
  exact hu'.trans (h.trans (mul_le_mul_of_nonneg_right hC (by positivity)))

theorem change_local (hd : 1 ≤ d) (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1) (hm : X.j ≤ m)
    (ht1 : stageScale u X.j m ≤ 1) (a : Fin X.length) (i : Torus d m) (hi : i ∈ X.change a) :
    physicalDistance d m i (X.anchor a) ≤ radius d (stageScale u X.j m) := by
  have hp : i ∈ patch X.j X.A X.L X.M X.F (X.anchor a) := by
    rw [patch,ite_eq_right (X.good a).1]
    exact hi
  obtain ⟨x,hx,he,hxi⟩ := near X.j X.A X.L X.M X.F hp
  obtain ⟨hy,he'⟩ := Finset.mem_filter.mp (X.anchor_core a)
  let b : X.A := ⟨x,core_sub X.A X.j hx⟩
  let b' : X.A := ⟨X.anchor a,core_sub X.A X.j hy⟩
  have hR : 0 ≤ separationRadius X.j := by unfold separationRadius; positivity
  have hcard := (Snapshot.mem_small X.A X.j b).mp (core_small X.A X.j hx)
  have hr := Snapshot.component_radius X.A _ hR b b' (Snapshot.cutoff d X.j m) hcard
    (same_centre X.j X.A (x := b) (y := b') (he.trans he'.symm))
  let t := stageScale u X.j m
  have ht : 0 < t := scale_pos hu _ _
  have hu' : t ≤ stageScale 1 X.j m :=
    add_le_add (div_le_div_of_nonneg_right hu.2 (by positivity))
      (div_le_div_of_nonneg_right hu.2 (by positivity))
  have hcut : (Snapshot.cutoff d X.j m : ℝ) ≤ t ^ (-nu d) :=
    (Nat.floor_le (by unfold stageScale; positivity : 0 ≤ stageScale 1 X.j m ^ (-nu d))).trans
      (Real.rpow_le_rpow_of_nonpos ht hu' (neg_nonpos.mpr (nu_range hd).1.le))
  have hxa : physicalDistance d m x (X.anchor a) ≤ t ^ (-nu d) * separationRadius X.j :=
    hr.trans (mul_le_mul_of_nonneg_right hcut hR)
  have hix : physicalDistance d m i x ≤ t ^ (-nu d) * separationRadius X.j := by
    have hh : 1 ≤ t ^ (-nu d) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 (neg_nonpos.mpr (nu_range hd).1.le)
    rw [physicalDistance,SimpleGraph.dist_comm]
    exact (hxi.trans (ins_le_sep X.j)).trans (le_mul_of_one_le_left hR hh)
  have htri : physicalDistance d m i (X.anchor a) ≤
      physicalDistance d m i x + physicalDistance d m x (X.anchor a) := by
    unfold physicalDistance
    exact_mod_cast (SolS78.nnGraph_connected_proof (d := d) (m := m)).dist_triangle
  refine htri.trans ((add_le_add hix hxa).trans ?_)
  rw [← two_mul,← mul_assoc]
  exact (radius_bounds d hu hm).1

def trace (hd : 1 ≤ d) (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1)
    (ht1 : stageScale u X.j m ≤ 1) : ClearingGeometry d m X.j X.j X.length u haloFactor where
  index := fun _ => X.j
  core := fun a => {X.anchor a}
  edits := fun _ => ∅
  anchor := X.anchor
  stages := fun _ => ⟨le_rfl,le_rfl⟩
  anchorMem := fun _ => Finset.mem_singleton_self _
  eligible := by
    intro a
    simpa using Real.rpow_le_rpow_of_exponent_ge (scale_pos hu X.j m) ht1
      (neg_nonpos.mpr (nu_range hd).1.le)
  coreRadius := by
    intro a x hx
    rw [Finset.mem_singleton] at hx
    subst x
    rw [physicalDistance,SimpleGraph.dist_self,Nat.cast_zero]
    have := scale_pos hu X.j m
    unfold separationRadius
    positivity
  separated := by
    intro a b hab _ x hx y hy
    rw [Finset.mem_singleton.mp hx,Finset.mem_singleton.mp hy]
    exact X.anchor_separated a b hab
  groupSize := by
    intro a
    rw [Finset.card_empty,Nat.cast_zero]
    unfold haloFactor
    positivity
  locations := by simp

end Lane

theorem halo (d : ℕ) (hd : 3 ≤ d) :
    ∃ C₀ ≥ (512:ℝ), ∃ N : ℕ, ∀ {m : ℕ} (X : Lane d m) {u C : ℝ},
    C₀ ≤ C → u ∈ Set.Ioc (1 / 4 : ℝ) 1 → X.j ≤ m → stageScale u X.j m ≤ 1 →
    N ≤ X.j → clearingScheduled X.j m → ∀ x,
      (overlap (fun a => cube d m (X.anchor a) (200 * radius d (stageScale u X.j m))) x : ℝ) ≤
        C * stageScale u X.j m ^ (-(d:ℝ) * nu d) := by
  obtain ⟨N,K,_,hu⟩ := SolS78.uniform_clearing_geometry_proof d hd haloFactor
    (by norm_num [haloFactor])
  refine ⟨max 512 K,le_max_left _ _,N,?_⟩
  intro m X u C hC h hm ht hN hs x
  have h₁ := (hu m X.j X.j X.length u hN le_rfl hs h
    (X.trace (by omega) h ht)).2.2.2 x
  have h₂ := mul_le_mul_of_nonneg_left (radius_bounds d h hm).2
    (by norm_num : (0:ℝ) ≤ 200)
  rw [← mul_assoc,← mul_assoc] at h₂
  have := scale_pos h X.j m
  refine le_trans ?_ (h₁.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC)
    (by positivity)))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro a ha
  have ha' : x ∈ cube d m (X.anchor a) (200 * radius d (stageScale u X.j m)) := by
    let _ : DecidableEq (Torus d m) := Classical.decEq _
    exact (Finset.mem_filter.mp ha).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun i => ?_⟩⟩
  exact ((Finset.mem_filter.mp ha').2 i).trans h₂

end Anderson.Scheduling.Schedule.Replay.Metric
