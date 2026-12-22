module

public import General.ConcreteLayoutAddresses
public import General.ConcreteLayoutOrder
public import General.ConcreteTraceSplit

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! From the per-tile order tapes and three ordinary measurements to
the split-sweep test. A committed permutation can be the first trial
or a retry. The tests refer only to actual slots of its own tile. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 Scales Split Sweep
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator

variable {d m j : ℕ} {g H : ℝ} {S : Finset (Torus d m)}
variable (B : StageBoxes d m j g H S) (U : Anchors d m g)

def address (i : Fin B.cover.count) := atSite (j+1) 0 (B.anchor U i)

def rank := (address_order (B.address U) (B.address_inj U)).choose

theorem rank_iff (i l : Fin B.cover.count) :
    B.rank U i < B.rank U l ↔ B.address U i < B.address U l :=
  (address_order (B.address U) (B.address_inj U)).choose_spec i l

/-- The order uses the same finite indexing as the probabilistic score. -/
def numbered (i : Fin B.cover.count) :=
  (B.slots i).map (Fintype.equivFin ↥S).toEmbedding

theorem numbered_card (i : Fin B.cover.count) :
    (B.numbered i).card = (B.slots i).card := Finset.card_map _

def trialOrder (i : Fin B.cover.count) (job : ℕ) :=
  later d m g job (B.numbered i)

theorem trial_size (i : Fin B.cover.count) (job : ℕ) :
    (B.trialOrder i job).sites.card = (B.slots i).card := B.numbered_card i

instance countNonzero (S : Finset (Torus d m)) [Nonempty ↥S] :
    NeZero (Fintype.card ↥S) := ⟨Fintype.card_ne_zero⟩

section Permutation
variable [Nonempty ↥S] (job : Fin B.cover.count → ℕ) (z : Fin B.cover.count → Tape capacity)

/-- The selected job of each tile determines its entire permutation.
It may depend on the sample. The ordering across tiles is fixed by their
physical addresses and does not depend on these choices. -/
def visitList : TileList B.slots where
  rank := B.rank U
  next i k := (Fintype.equivFin ↥S).symm ((B.trialOrder i (job i)).nextSite k.val (z i))
  partition := B.unique_slot
  mem i k := by
    let O := B.trialOrder i (job i)
    have h : O.nextSite k.val (z i) ∈ B.numbered i := O.anti (z i) (Nat.zero_le k.val)
      (O.mem _ (by rw [show O.sites.card = _ from B.trial_size i _]; exact k.isLt) (z i))
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp h
    change Fintype.equivFin ↥S x = _ at he
    rwa [← he,Equiv.symm_apply_apply]
  injective i k l he := by
    apply Fin.ext
    apply (B.trialOrder i (job i)).different (z i) _ _ ((Fintype.equivFin ↥S).symm.injective he)
    · rw [B.trial_size]; exact k.isLt
    · rw [B.trial_size]; exact l.isLt
  onto i x hx := by
    have hh : Fintype.equivFin ↥S x ∈ B.numbered i := Finset.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨k,hk,he⟩ := (B.trialOrder i (job i)).reached (z i) hh
    rw [B.trial_size] at hk
    exact ⟨⟨k,hk⟩,(congrArg (Fintype.equivFin ↥S).symm he).trans (Equiv.symm_apply_apply _ x)⟩

theorem ordered {i l : Fin B.cover.count} (h : B.address U i < B.address U l)
    (k : Fin (B.slots i).card) (r : Fin (B.slots l).card) :
    (B.visitList U job z).time i k < (B.visitList U job z).time l r :=
  (B.visitList U job z).time_earlier ((B.rank_iff U i l).mpr h)
    (k.isLt.trans_le ((Finset.card_le_univ _).trans (Nat.le_succ _))) _

end Permutation

variable (L : TileList B.slots) (D : SplitSweep ↥S)

/-- A record computed at actual local slots of a single committed trial.
The other tiles are used only for the incoming matrix state. -/
def localTests : Prop :=
  let q := D.chain L.sequence L.length
  ∀ i, ∀ k ≤ (B.slots i).card,
    (∀ x ∈ B.cover.inner i,
      ‖(∑ r ∈ Finset.range k, q.stepLag D.t D.ref (L.time i r)) x‖ ≤
        S45.monitorBudget D.t .lag) ∧
    (∀ x ∈ B.cover.inner i,
      |(∑ r ∈ Finset.range k, q.stepRow D.t D.ref Finset.univ (L.time i r)) x| ≤
        S45.monitorBudget D.t .row) ∧
    ‖S45.mask (B.cover.inner i)
      (∑ r ∈ Finset.range k, q.stepJ D.t D.ref (L.time i r))‖ ≤ S45.monitorBudget D.t .matrix

private theorem idle (n l : ℕ) (h : L.sequence l = none) :
    let q := D.chain L.sequence n
    q.stepJ D.t D.ref l = 0 ∧ q.stepLag D.t D.ref l = 0 ∧
      q.stepL D.t D.ref l = 0 ∧ ∀ C, q.stepRow D.t D.ref C l = 0 := by
  let q := D.chain L.sequence n
  have he : q.state (l+1) = q.state l := by
    change D.live (kept L.sequence (l+1)) = D.live (kept L.sequence l)
    rw [kept,h]
  have hp : q.pivot l = none := by
    change (L.sequence l).map (fun i => (i,false)) = none
    rw [h]; rfl
  change q.stepJ _ _ _ = _ ∧ q.stepLag _ _ _ = _ ∧ q.stepL _ _ _ = _ ∧ ∀ C, q.stepRow _ _ C _ = _
  refine ⟨by simp [S45.Sequence.stepJ,hp],?_,by simp [S45.Sequence.stepL,hp],?_⟩
  · funext i
    simp [S45.Sequence.stepLag,he]
  · intro C
    funext i
    simp [S45.Sequence.stepRow,he]

theorem checked (ht : D.t = level g j m) (h : B.localTests L D)
    (n : ℕ) (hn : n ≤ L.length) :
    Checked D.t H (portDistance S) D.ref (D.chain L.sequence n) := by
  let q := D.chain L.sequence n
  refine ⟨B.cover.count,L.times n,B.cover.tile,B.cover.inner,fun _ h => L.unique hn h,
    L.prefix_sub n,?_,B.cover.overlap,?_,?_⟩
  · intro l _ x hx i hi
    change (L.sequence l).map (fun a => (a,false)) = some x at hx
    cases he : L.sequence l with
    | none => simp [he] at hx
    | some a =>
      rw [he,Option.map_some,Option.some.injEq] at hx
      rw [← hx]
      exact (B.port_iff i a false).mpr (L.site hn he hi)
  · rw [ht]
    exact B.cover.buffer
  · intro i
    have h₁ := L.sum_times hn i (q.stepLag D.t D.ref)
      (fun l hl => (idle B L D n l hl).2.1)
    have h₂ := L.sum_times hn i (q.stepRow D.t D.ref Finset.univ)
      (fun l hl => (idle B L D n l hl).2.2.2 Finset.univ)
    have h₃ := L.sum_times hn i (q.stepJ D.t D.ref)
      (fun l hl => (idle B L D n l hl).1)
    unfold S45.Sequence.lagRecord S45.Sequence.rowRecord S45.Sequence.Jrecord
    rw [h₁,h₂,h₃]
    exact h i _ (L.cutoff_le n i)

/-- Ordinary stages use two additional measurements, namely the
coordinate pullback of L and the rows restricted to the reserve. -/
def recordAt (i : Fin B.cover.count) (k : ℕ) : Prop :=
  let q := D.chain L.sequence L.length
  S45.localBudget B.cover i
    (∑ r ∈ Finset.range k, q.stepJ D.t D.ref (L.time i r))
    (∑ r ∈ Finset.range k, q.stepL D.t D.ref (L.time i r))
    (∑ r ∈ Finset.range k, q.stepLag D.t D.ref (L.time i r))
    (∑ r ∈ Finset.range k, q.stepRow D.t D.ref Finset.univ (L.time i r))
    (∑ r ∈ Finset.range k, q.stepRow D.t D.ref (SplitSweep.ports ∅) (L.time i r))

def fiveTests : Prop :=
  ∀ i, ∀ k ≤ (B.slots i).card, B.recordAt L D i k

theorem formCheckedAt (ht : D.t = level g j m) (n : ℕ) (hn : n ≤ L.length)
    (h : ∀ i, B.recordAt L D i (L.cutoff n i)) :
    FormChecked B.cover D.ref (SplitSweep.ports ∅) (D.chain L.sequence n) := by
  let q := D.chain L.sequence n
  refine ⟨L.times n,fun _ h => L.unique hn h,L.prefix_sub n,?_,?_⟩
  · intro l _ x hx i hi
    change (L.sequence l).map (fun a => (a,false)) = some x at hx
    cases he : L.sequence l with
    | none => simp [he] at hx
    | some a =>
      rw [he,Option.map_some,Option.some.injEq] at hx
      rw [← hx]
      exact (B.port_iff i a false).mpr (L.site hn he hi)
  · intro i
    have h₁ := L.sum_times hn i (q.stepJ D.t D.ref) (fun l hl => (idle B L D n l hl).1)
    have h₂ := L.sum_times hn i (q.stepL D.t D.ref) (fun l hl => (idle B L D n l hl).2.2.1)
    have h₃ := L.sum_times hn i (q.stepLag D.t D.ref) (fun l hl => (idle B L D n l hl).2.1)
    have h₄ (C) := L.sum_times hn i (q.stepRow D.t D.ref C)
      (fun l hl => (idle B L D n l hl).2.2.2 C)
    unfold S45.Sequence.Jrecord S45.Sequence.Lrecord S45.Sequence.lagRecord S45.Sequence.rowRecord
    rw [ht] at h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,h₄]
    have hh := h i
    unfold recordAt at hh
    rw [ht] at hh
    exact hh

theorem formChecked (ht : D.t = level g j m) (h : B.fiveTests L D)
    (n : ℕ) (hn : n ≤ L.length) :
    FormChecked B.cover D.ref (SplitSweep.ports ∅) (D.chain L.sequence n) :=
  B.formCheckedAt L D ht n hn (fun i => h i _ (L.cutoff_le n i))

theorem localPass (ht : D.t = level g j m) (h : B.localTests L D) :
    D.LocalPass (fun x y : S => physicalDistance d m x.val y.val) H :=
  ⟨L.sequence,L.length,L.fresh,L.exhausted,B.checked L D ht h⟩

theorem lastPass (hm : startDepth g ≤ m)
    (B' : StageBoxes d m m g H S) (L' : TileList B'.slots)
    (ht : D.t = 2 * height g m) (h : B'.localTests L' D) :
    D.LocalPass (fun x y : S => physicalDistance d m x.val y.val) H := by
  apply B'.localPass L' D _ h
  rw [ht,level,← height_eq hm,two_mul]

end Anderson.Scheduling.Schedule.Replay.StageBoxes
