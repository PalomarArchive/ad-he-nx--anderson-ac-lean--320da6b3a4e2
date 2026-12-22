module

public import General.LaneUpdate

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Restore the partition after the ordinary lane. The mask at the
next level drops all newly lost sites. Each retained output can still
be used in the next matrix, with no restriction on the number of losses. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Lane
open MeasureTheory Scales Split Set Function AndersonAC.S78 StageBoxes
open scoped Classical
attribute [local instance] Piece.inhabited
set_option maxHeartbeats 850000

variable {P : Law} {d m j : ℕ} {g H C E K : ℝ}
variable {W : Split P (rarity d)} {U : Anchors d m g} {J : Journal d m} {R : Record d m}
variable {L : Pieces d m j (laneStart d m (j+1) 0) g} (D : Lane W U H C (j+1) 0 L)
variable {hj : startDepth g ≤ j} {hm : j ≤ m} {hc : 10*H ≤ C}

abbrev endInfo (k : L.Key) := info g (laneEnd d m (j+1) 0)
  (liveAccess g (j+1) (L.cell k).live (L.cell k).pending)

def lostPattern (k : L.Key) (ω : Sample d m) : Sites d m :=
  Finset.univ.filter fun x => ω ∈ D.localFlag k (atSite (j+1) 0 (ordinaryAnchor U j x))

def part (k : L.Key) (G : Sites d m) :=
  (L.cell k).domain ∩ {ω | D.lostPattern k ω = G}

variable {D}

theorem later (k : L.Key) : (L.cell k).space ≤ endInfo (L := L) k := by
  refine info.weaken ?_ ?_
  · unfold laneStart laneEnd
    exact Nat.mul_le_mul_right _ (by omega)
  · rintro x n ⟨hl,ha,rfl⟩
    exact ⟨_,Nat.sub_le_sub_right (Nat.le_succ _) _,hl,ha,rfl⟩

theorem Normal.part_known (h : Normal W U E D K hj hm hc) (k : L.Key) (G : Sites d m) :
    MeasurableSet[endInfo (L := L) k] (D.part k G) := by
  refine ((later k) _ (L.cell k).retained).inter ?_
  let : MeasurableSpace (Sample d m) := endInfo (L := L) k
  apply known_finset (f := D.lostPattern k) _ G
  intro x
  simp only [lostPattern,Finset.mem_filter,Finset.mem_univ,true_and,ofPred_mem_eq]
  exact h.exit k _ _ (D.local_known k (lane_bounds (j+1) 0 (ordinaryAnchor U j x)).2)

theorem written.losses_eq (hw : D.written J) (k : L.Key) {ω : Sample d m}
    (hk : ω ∈ (L.cell k).domain) : losses U J j ω = D.lostPattern k ω := by
  ext x
  let z := ordinaryAnchor U j x
  let l := atSite (j+1) 0 z
  have he := hw l (lane_bounds _ _ _).1 (lane_bounds _ _ _).2
  rw [show decode d m l = ((j+1,0),z) from (decode d m).apply_symm_apply _] at he
  simp only [losses,lostPattern,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [show ordinaryAnchor U j x = z from rfl,he]
  simpa only [mem_inter_iff,hk,true_and] using Set.ext_iff.mp (D.restricted k l) ω

theorem Normal.remember (h : Normal W U E D K hj hm hc) (hw : D.written J)
    (hL : L.remembers J) (k : L.Key) (l : ℕ) (hl : l < laneEnd d m (j+1) 0) :
    MeasurableSet[endInfo (L := L) k] ((L.cell k).domain ∩ J.event (decode d m l)) := by
  by_cases hh : l < laneStart d m (j+1) 0
  · exact later k _ (hL k l hh)
  rw [hw l (le_of_not_gt hh) hl,D.restricted]
  exact (later k _ (L.cell k).retained).inter (h.exit k _ _ (D.local_known k hl))

def afterValues (D : Lane W U H C (j+1) 0 L) (k : L.Key) (ω : Sample d m) :=
  ((L.cell k).state ω |>.advance g j m (D.values k ω)).V

theorem Normal.after_known (h : Normal W U E D K hj hm hc) (k : L.Key) :
    Measurable[endInfo (L := L) k] (D.afterValues k) := by
  let : MeasurableSpace (Sample d m) := endInfo (L := L) k
  have hv := (L.cell k).potential.mono (later k) le_rfl
  refine Measurable.of_eval fun x => ?_
  simp only [afterValues,Potential.advance,Piece.state]
  by_cases hx : x ∈ (L.cell k).live
  · simp only [hx,ite_true]
    exact ((measurable_pi_apply x).comp hv).add
      (measurable_const.mul ((measurable_pi_apply x).comp (h.known k)))
  · simp only [hx,ite_false]
    exact (measurable_pi_apply x).comp hv

/-- The state before the preceding ordinary pass is measurable here
as well. Its diagonal is used unchanged in the subsequent clearings. -/
def carries {d m j a : ℕ} {g : ℝ} (M : Pieces d m j a g)
    (f : Sample d m → Potential (Torus d m)) : Prop :=
  ∀ k, ∃ V : Sample d m → Torus d m → ℝ, Measurable[(M.cell k).space] V ∧
    ∀ ω ∈ (M.cell k).domain, (f ω).live = (M.cell k).live ∧ (f ω).V = V ω

theorem Normal.exit_partition (h : Normal W U E D K hj hm hc) (hw : D.written J)
    (hL : L.remembers J) (hr : R.replacement j = D.replaceAt)
    {f : Sample d m → Potential (Torus d m)} (hf : L.describes f) :
    ∃ M : Pieces d m (j+1) (laneStart d m (j+1) 1) g,
      M.describes (fun ω => middle W U J R j ω (f ω)) ∧ M.remembers J ∧ carries M f := by
  let G (k : L.Key) (z : Sites d m) := (L.cell k).pending ∪ (z ∩ (L.cell k).live)
  have he : laneEnd d m (j+1) 0 = laneStart d m (j+1) 1 := by
    simp [laneEnd,laneStart]
  rw [← he]
  have enlarge (k : L.Key) (z : Sites d m) :
      endInfo (L := L) k ≤ info g (laneEnd d m (j+1) 0) (liveAccess g (j+1) (L.cell k).live (G k z)) := by
    refine info.weaken le_rfl ?_
    rintro x n ⟨hx,hh,rfl⟩
    exact ⟨_,le_rfl,hx,fun hp => hh (Finset.mem_union.mpr (Or.inl hp)),rfl⟩
  let cells : L.Key × Sites d m → Piece d m (j+1) (laneEnd d m (j+1) 0) g :=
    fun p => ⟨(L.cell p.1).live,G p.1 p.2,D.afterValues p.1,D.part p.1 p.2,
      (L.cell p.1).inhabited,enlarge p.1 p.2 _ (h.part_known _ _),
      (h.after_known p.1).mono (enlarge p.1 p.2) le_rfl⟩
  have hd : Pairwise (Disjoint on (fun k => (cells k).domain)) := by
    rintro ⟨k,z⟩ ⟨l,y⟩ hh
    refine Set.disjoint_left.mpr fun ω hx hy => hh ?_
    have he := (L.key_eq hx.1).symm.trans (L.key_eq hy.1)
    change k = l at he
    subst l
    exact Prod.ext rfl (Eq.trans (Eq.symm hx.2) hy.2)
  have hcov (ω) : ∃ k, ω ∈ (cells k).domain := ⟨(L.key ω,D.lostPattern (L.key ω) ω),L.mem ω,rfl⟩
  refine ⟨{Key := L.Key × Sites d m,cell := cells,separate := hd,covers := hcov},?_,?_,?_⟩
  · rintro ⟨k,z⟩ ω hw'
    change ω ∈ D.part k z at hw'
    have hZ := (hw.losses_eq k hw'.1).trans hw'.2
    have hξ := h.install hw hr k hw'.1 (hf k ω hw'.1)
    let ξ := deltaValue W U J R j ω (f ω)
    have hval : ∀ x ∈ (L.cell k).live, ξ x = D.values k ω x := by
      intro x hx
      exact (congrFun hξ ⟨x,hx⟩).symm.trans (values_eq _ _ _).symm
    change midway g (f ω) j (losses U J j ω) ξ = (cells (k,z)).state ω
    rw [hZ,hf k ω hw'.1]
    simp only [midway,Piece.state,Potential.markPending,Potential.advance,cells,G,afterValues,
      Potential.mk.injEq,true_and]
    funext x
    by_cases hx : x ∈ (L.cell k).live
    · simp [hx,hval x hx]
    · simp [hx]
  · rintro ⟨k,z⟩ l hl
    have hm' := (h.part_known k z).inter (h.remember hw hL k l hl)
    rw [← inter_assoc,inter_eq_self_of_subset_left (show D.part k z ⊆ (L.cell k).domain
      from inter_subset_left)] at hm'
    exact enlarge k z _ hm'
  · rintro ⟨k,z⟩
    refine ⟨(L.cell k).V,(L.cell k).potential.mono ((later k).trans (enlarge k z)) le_rfl,?_⟩
    intro ω hw'
    change ω ∈ D.part k z at hw'
    rw [hf k ω hw'.1]
    exact ⟨rfl,rfl⟩

end Anderson.Scheduling.Schedule.Replay.Lane
