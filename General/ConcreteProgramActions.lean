module

public import General.ConcreteProgramAnchors
public import General.ProgramData

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Replay of one ordinary pass and one batch of clearings from a journal.
For a failed ordinary tile the numerical increments can come from the retry.
At a failed clearing all inspected sites become pending. At a successful one
the pending core receives its actual site values and the exterior receives
the residuals. The snapshot is frozen throughout this batch. -/

noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History Potential
open scoped Classical
set_option maxHeartbeats 1500000

variable {P : Law} {d m : ℕ} {g H Ch : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (U : Anchors d m g)
variable (J : Journal d m)

theorem flags_ordinary {k : ℕ} (x : Torus d m) :
    flags T U J ⟨k+1,.tile,ordinaryAnchor U k x⟩ =
      J.event ((k+1,0),ordinaryAnchor U k x) := by
  unfold flags
  rw [occurrence_later]
  · change J.event (decode d m (index d m _)) = _
    rw [decoded]
    rfl
  · intro b he
    have hh : startDepth g + 1 = k + 1 := congrArg BirthLabel.scale he
    have hh' : k = startDepth g := by omega
    subst k
    simp only [ordinaryAnchor] at he
    exact Bool.false_ne_true (U.label_inj (j := home g x) (a := false) (b := true) he).2

theorem flags_clearing (j : ℕ) (x : Torus d m) :
    flags T U J ⟨j,.clearing,x⟩ = J.event ((j,1),x) := by
  unfold flags
  rw [occurrence_later]
  · change J.event (decode d m (index d m _)) = _
    rw [decoded]
    rfl
  · intro b he
    have hh : BirthType.tile = BirthType.clearing := congrArg BirthLabel.kind he
    contradiction

/-- Component representative, chosen only from its set of vertices. -/
def representative (S : Finset (Torus d m)) :=
  if h : S.Nonempty then h.choose else 0

def centre (A : Finset (Torus d m)) (j : ℕ) (x : Torus d m) : Torus d m :=
  if h : x ∈ A then
    representative ((Snapshot.members A j ⟨x,h⟩).map (Function.Embedding.subtype _))
  else x

theorem centre_constant {A : Finset (Torus d m)} {j : ℕ} {x y : A}
    (h : (snapshotGraph d m A (separationRadius j)).Reachable x y) :
    centre A j x.val = centre A j y.val := by
  simp only [centre,dif_pos x.property,dif_pos y.property]
  rw [Snapshot.same_component A j h]

theorem centre_near (hd : 1 ≤ d) {A : Finset (Torus d m)} {j : ℕ}
    {x : Torus d m} (hx : x ∈ core A j) :
    physicalDistance d m x (centre A j x) ≤ reachBound d j := by
  have ha := core_sub A j hx
  let a : A := ⟨x,ha⟩
  let S := (Snapshot.members A j a).map (Function.Embedding.subtype _)
  have hn : S.Nonempty := ⟨x,Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,SimpleGraph.Reachable.refl _⟩,rfl⟩⟩
  have hs : centre A j x ∈ S := by
    rw [centre,dif_pos ha]
    change representative S ∈ S
    rw [representative,dif_pos hn]
    exact hn.choose_spec
  obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hs
  have hcard := (Snapshot.mem_small A j a).mp (core_small A j hx)
  have hR : 0 ≤ separationRadius j := by unfold separationRadius; positivity
  have hh := Snapshot.component_radius A _ hR a z (Snapshot.cutoff d j m) hcard
    (Finset.mem_filter.mp hz).2
  rw [← he]
  exact hh.trans ((mul_le_mul_of_nonneg_right
    (Nat.floor_le (by unfold stageScale; positivity : 0 ≤ stageScale 1 j m ^ (-nu d))) hR).trans
    (Snapshot.snapshot_radius_bound d j m hd))

abbrev Sites (d m : ℕ) := Finset (Torus d m)
abbrev Inspections (d m : ℕ) := Torus d m → Sites d m

section Wave
variable (j : ℕ) (A L : Sites d m) (M : Inspections d m) (F : Sites d m)

def foot (x : Torus d m) : Sites d m :=
  insert x ((ball j x ∩ M (centre A j x)) ∩ (L \ A))

def wave : Sites d m := (core A j).biUnion (foot j A L M)

def rollback : Sites d m :=
  ((core A j).filter fun x => centre A j x ∈ F).biUnion (foot j A L M)

def removed : Sites d m := wave j A L M \ rollback j A L M F

theorem rollback_sub : rollback j A L M F ⊆ wave j A L M := by
  intro i hi
  obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨x,(Finset.mem_filter.mp hx).1,h⟩

theorem wave_sub : wave j A L M ⊆ zone A j := by
  intro i hi
  obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hi
  refine Finset.mem_biUnion.mpr ⟨x,hx,?_⟩
  rcases Finset.mem_insert.mp h with rfl|hs
  · simp [ball]
  · exact (Finset.mem_inter.mp (Finset.mem_inter.mp hs).1).1

theorem wave_cases {i : Torus d m} (hi : i ∈ wave j A L M) :
    i ∈ core A j ∨ i ∈ L \ A := by
  obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hi
  rcases Finset.mem_insert.mp h with rfl|hs
  · exact Or.inl hx
  · exact Or.inr (Finset.mem_inter.mp hs).2

theorem wave_core {i : Torus d m} (hi : i ∈ A) :
    i ∈ wave j A L M ↔ i ∈ core A j := by
  constructor
  · intro h
    exact (wave_cases j A L M h).resolve_right (fun hs => (Finset.mem_sdiff.mp hs).2 hi)
  · intro h
    exact Finset.mem_biUnion.mpr ⟨i,h,Finset.mem_insert_self _ _⟩

theorem wave_split :
    rollback j A L M F ∪ (removed j A L M F ∩ A ∪ (removed j A L M F \ A)) =
      wave j A L M := by
  ext i
  have h : i ∈ rollback j A L M F → i ∈ wave j A L M := fun hi => rollback_sub j A L M F hi
  simp only [removed,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

theorem wave_external :
    removed j A L M F \ A ⊆ L \ (A ∪ (rollback j A L M F ∩ L)) := by
  intro i hi
  obtain ⟨hr,ha⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hw,hf⟩ := Finset.mem_sdiff.mp hr
  have hl := (wave_cases j A L M hw).resolve_left (fun h => ha (core_sub A j h))
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hl).1,
    Finset.notMem_union.mpr ⟨ha,fun h => hf (Finset.mem_inter.mp h).1⟩⟩

end Wave

def losses (k : ℕ) (ω : Sample d m) : Sites d m :=
  Finset.univ.filter fun x => ω ∈ J.event ((k+1,0),ordinaryAnchor U k x)

def bad (j : ℕ) (ω : Sample d m) : Sites d m :=
  Finset.univ.filter fun x => ω ∈ J.event ((j,1),x)

theorem losses_birth (hd : 1 ≤ d) (hm : 0 < m) (hk : d ≤ startDepth g)
    {k : ℕ} (h : startDepth g ≤ k) (hc : (d:ℝ) ≤ Ch) (ω : Sample d m)
    (x : Torus d m) (hx : x ∈ losses U J k ω) :
    freshMark Ch (flags T U J) (k+1) x ω := by
  refine ⟨⟨k+1,.tile,ordinaryAnchor U k x⟩,rfl,?_,ordinary_near U hd hm hk h hc x⟩
  rw [flags_ordinary]
  exact (Finset.mem_filter.mp hx).2

theorem rollback_birth (hd : 1 ≤ d) (hc : 2 ≤ Ch)
    (j : ℕ) (ω : Sample d m) (A L : Sites d m) (M : Inspections d m)
    (x : Torus d m) (hx : x ∈ rollback j A L M (bad J j ω)) :
    freshMark Ch (flags T U J) j x ω := by
  obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hy,hfail⟩ := Finset.mem_filter.mp hy
  refine ⟨⟨j,.clearing,centre A j y⟩,rfl,?_,?_⟩
  · rw [flags_clearing]
    exact (Finset.mem_filter.mp hfail).2
  · have hxy' : physicalDistance d m x y ≤ reachBound d j := by
      rcases Finset.mem_insert.mp hxy with rfl|he
      · simp only [physicalDistance,SimpleGraph.dist_self,Nat.cast_zero]
        unfold reachBound
        positivity
      have hh := (mem_ball j).mp (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1
      rw [physicalDistance,SimpleGraph.dist_comm] at hh
      exact hh.trans ((ins_le_sep j).trans (sep_le_reach hd j))
    have htri : physicalDistance d m x (centre A j y) ≤
        physicalDistance d m x y + physicalDistance d m y (centre A j y) := by
      unfold physicalDistance
      exact_mod_cast (AndersonAC.SolS78.nnGraph_connected_proof (d := d) (m := m)).dist_triangle
    have hh := htri.trans (add_le_add hxy' (centre_near hd hy))
    rw [← two_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hc (by unfold reachBound; positivity))

end Anderson.Scheduling.Schedule.Replay
