module

public import General.ConcreteDecayScale
public import General.ConcreteProgramActions
public import AndersonAC.S78Metric.Metric
public import AndersonAC.AgentS78Geo.TerminalMetric

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A clearing wave preserves the collapsed metric. Only the inspection
counts for components actually committed matter. Distinct groups use the
same snapshot, so their cores are separated even if the wave contains
many groups. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 History Split Scales
open scoped Classical
variable {d m : ℕ} (j : ℕ) (A L : Sites d m) (M : Inspections d m) (F : Sites d m)

/-- The chosen representative belongs to its own component. -/
private theorem mem_centre (x : A) :
    ∃ z : A, (snapshotGraph d m A (separationRadius j)).Reachable x z ∧
      z.val = centre A j x.val := by
  let S := (Snapshot.members A j x).map (Function.Embedding.subtype _)
  have hn : S.Nonempty := ⟨x.val,Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,SimpleGraph.Reachable.refl _⟩,rfl⟩⟩
  have hs : centre A j x.val ∈ S := by
    rw [centre,dite_eq_left x.property]
    change representative S ∈ S
    rw [representative,dite_eq_left hn]
    exact hn.choose_spec
  obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hs
  exact ⟨z,(Finset.mem_filter.mp hz).2,he⟩

theorem same_centre {x y : A} (h : centre A j x.val = centre A j y.val) :
    (snapshotGraph d m A (separationRadius j)).Reachable x y := by
  obtain ⟨u,hu,heu⟩ := mem_centre j A x
  obtain ⟨v,hv,hev⟩ := mem_centre j A y
  have he : u = v := Subtype.ext (heu.trans (h.trans hev.symm))
  subst v
  exact hu.trans hv.symm

def group (c : Torus d m) : Sites d m :=
  (core A j).filter fun x => centre A j x = c

theorem group_size (c : Torus d m) : (group j A c).card ≤ Snapshot.cutoff d j m := by
  by_cases hn : (group j A c).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hx',he⟩ := Finset.mem_filter.mp hx
    let a : A := ⟨x,core_sub A j hx'⟩
    have hc := (Snapshot.mem_small A j a).mp (core_small A j hx')
    have hs : group j A c ⊆ (Snapshot.members A j a).map (Function.Embedding.subtype _) := by
      intro y hy
      obtain ⟨hy',he'⟩ := Finset.mem_filter.mp hy
      let b : A := ⟨y,core_sub A j hy'⟩
      exact Finset.mem_map.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        same_centre j A (x := a) (y := b) (he.trans he'.symm)⟩,rfl⟩
    exact (Finset.card_le_card hs).trans (by rw [Finset.card_map]; exact hc)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
    exact Nat.zero_le _

/-- All terminals contributed by one successful component. -/
def patch (c : Torus d m) : Sites d m :=
  if c ∈ F then ∅ else (group j A c).biUnion (foot j A L M)

theorem covered : (L \ removed j A L M F)ᶜ ⊆ Lᶜ ∪ Finset.univ.biUnion (patch j A L M F) := by
  intro i hi
  by_cases h : i ∈ L
  · have hr : i ∈ removed j A L M F := by
      by_contra hn
      exact Finset.mem_compl.mp hi (Finset.mem_sdiff.mpr ⟨h,hn⟩)
    obtain ⟨hw,hf⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨x,hx,hxi⟩ := Finset.mem_biUnion.mp hw
    have hs : centre A j x ∉ F := fun he =>
      hf (Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩,hxi⟩)
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨centre A j x,Finset.mem_univ _,?_⟩))
    rw [patch,ite_eq_right hs]
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩,hxi⟩
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_compl.mpr h))

theorem patch_size (hd : 1 ≤ d) {t : ℝ} (hb : ∀ c ∉ F, (M c).card ≤ heatLimit t)
    (c : Torus d m) : (patch j A L M F c).card ≤ cap j t := by
  rw [patch]
  split
  · simp
  rename_i h
  have hs : (group j A c).biUnion (foot j A L M) ⊆ group j A c ∪ M c := by
    intro i hi
    obtain ⟨x,hx,hxi⟩ := Finset.mem_biUnion.mp hi
    rcases Finset.mem_insert.mp hxi with rfl|he
    · exact Finset.mem_union.mpr (Or.inl hx)
    have hm := (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).2
    rw [(Finset.mem_filter.mp hx).2] at hm
    exact Finset.mem_union.mpr (Or.inr hm)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((group_size j A c).trans (cutoff_bound hd _ _)) (hb c h)))

theorem near {u c : Torus d m} (hu : u ∈ patch j A L M F c) :
    ∃ x ∈ core A j, centre A j x = c ∧ physicalDistance d m x u ≤ inspectionRadius j := by
  unfold patch at hu
  split at hu
  · simp at hu
  obtain ⟨x,hx,hxu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  refine ⟨x,hx,he,?_⟩
  rcases Finset.mem_insert.mp hxu with rfl|h
  · simp only [physicalDistance,SimpleGraph.dist_self,Nat.cast_zero]
    unfold inspectionRadius
    positivity
  exact (mem_ball j).mp (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1

private theorem triangle (x y z : Torus d m) :
    physicalDistance d m x z ≤ physicalDistance d m x y + physicalDistance d m y z := by
  unfold physicalDistance
  exact_mod_cast (SolS78.nnGraph_connected_proof (d := d) (m := m)).dist_triangle

theorem separate_points {c c' : Torus d m} (hne : c ≠ c') {u v : Torus d m}
    (hu : ∃ x ∈ core A j, centre A j x = c ∧ physicalDistance d m x u ≤ inspectionRadius j)
    (hv : ∃ y ∈ core A j, centre A j y = c' ∧ physicalDistance d m y v ≤ inspectionRadius j) :
    separationRadius j - 2*inspectionRadius j ≤ physicalDistance d m u v := by
  obtain ⟨x,hx,he,hxu⟩ := hu
  obtain ⟨y,hy,he',hyv⟩ := hv
  have hxy : separationRadius j < physicalDistance d m x y := by
    by_contra! h
    let a : A := ⟨x,core_sub A j hx⟩
    let b : A := ⟨y,core_sub A j hy⟩
    have hh := centre_constant (close_connected A j (x := a) (y := b) h)
    exact hne (he.symm.trans (hh.trans he'))
  have hvy : physicalDistance d m v y ≤ inspectionRadius j := by
    rwa [physicalDistance,SimpleGraph.dist_comm]
  linarith [triangle x u y,triangle u v y]

theorem separated (c c' : Torus d m) (hne : c ≠ c')
    (u : Torus d m) (hu : u ∈ patch j A L M F c)
    (v : Torus d m) (hv : v ∈ patch j A L M F c') :
    separationRadius j - 2*inspectionRadius j ≤ physicalDistance d m u v := by
  exact separate_points j A hne (near j A L M F hu) (near j A L M F hv)

theorem metric_extension {g : ℝ} (hg : 0 < g) (hs : g ≤ 1) (hn : 2 ≤ startDepth g)
    (hj : startDepth g ≤ j) (hm : j+1 ≤ m) (h : initial g m ≤ smallLevel)
    (O : Torus d m → Sites d m) (T : Sites d m)
    (hsize : ∀ c, (O c).card ≤ cap (j+1) (level g (j+1) m))
    (hsep : ∀ c c', c ≠ c' → ∀ u ∈ O c, ∀ v ∈ O c',
      separationRadius (j+1) - 2*inspectionRadius (j+1) ≤ physicalDistance d m u v)
    (hT : T ⊆ Lᶜ ∪ Finset.univ.biUnion O)
    (hold : ∀ u v, slope j * physicalDistance d m u v - error (level g j m) ≤
      terminalDistance (nnGraph d m) Lᶜ u v) (u v : Torus d m) :
    slope (j+1) * physicalDistance d m u v - error (level g (j+1) m) ≤
      terminalDistance (nnGraph d m) T u v := by
  have hconn : (nnGraph d m).Connected := SolS78.nnGraph_connected_proof
  obtain ⟨hmargin,hslope,herr⟩ := wave_budget hg hs hn hj hm h
  have hμ : 0 ≤ error (level g j m) := by
    have := level_pos hg j m
    unfold error
    positivity
  have hmetric := SolS78.assembly_metric_proof (nnGraph d m) hconn Lᶜ
    O (slope j) (error (level g j m))
    (separationRadius (j+1)) (inspectionRadius (j+1)) (cap (j+1) (level g (j+1) m))
    (slope_pos j) hμ hold hsize
    hsep hmargin u v
  refine le_trans ?_ (hmetric.trans
    (AgentS78Geo.terminalDistance_antitone hconn hT u v))
  rw [sub_sub]
  exact sub_le_sub (mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg _)) herr

theorem wave_metric {g : ℝ} (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hn : 2 ≤ startDepth g)
    (hj : startDepth g ≤ j) (hm : j+1 ≤ m) (h : initial g m ≤ smallLevel)
    (hb : ∀ c ∉ F, (M c).card ≤ heatLimit (level g (j+1) m))
    (hold : ∀ u v, slope j * physicalDistance d m u v - error (level g j m) ≤
      terminalDistance (nnGraph d m) Lᶜ u v) (u v : Torus d m) :
    slope (j+1) * physicalDistance d m u v - error (level g (j+1) m) ≤
      terminalDistance (nnGraph d m) (L \ removed (j+1) A L M F)ᶜ u v := by
  exact metric_extension j L hg hs hn hj hm h (patch (j+1) A L M F) _
    (patch_size (j+1) A L M F hd hb) (separated (j+1) A L M F)
    (covered (j+1) A L M F) hold u v

end Anderson.Scheduling.Schedule.Replay.Metric
