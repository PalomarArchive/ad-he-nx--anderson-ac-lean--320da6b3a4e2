module

public import General.ConcreteLayoutMatch
public import General.ConcreteLayoutIncoming

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Bootstrap the actual readout from a committed trial on each nonempty
tile. A prestate screen for a slot is obtained from the already checked
physical records up to that slot. There is no assumption that all
prestate screens pass, nor is there any sampling hypothesis on which
passing trial was selected.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j : ℕ} {g H C E : ℝ} {S : Finset (Torus d m)}
variable (B : StageBoxes d m j g H S) [Nonempty ↥S] (W : Split P (rarity d))
variable (L : TileList B.slots) (D : SplitSweep ↥S)

def Committed (C : ℝ) : Prop :=
  ∀ i, (B.slots i).Nonempty →
    ∃ (T : B.Play i W) (ω : Sample d m) (n : ℕ) (A : Set (Sample d m))
      (hp : T.Ready C n) (ha : MeasurableSet[T.history 0] A),
      T.Matches L D ω ∧ ω ∉ (T.score hp ha).crossing

def Verified (n : ℕ) : Prop :=
  FormChecked B.cover D.ref (SplitSweep.ports ∅) (D.chain L.sequence n)

def Guard (C : ℝ) (n : ℕ) : Prop :=
  D.Readable (dist := fun x y => physicalDistance d m x.val y.val)
    B.cover (pull S (Data.lattice d m)) C (kept L.sequence n)

variable {B W L D}

theorem Committed.record (h : B.Committed W L D C) (hD : D.Physical E)
    (ht : D.t = level g j m) (n : ℕ) (i : Fin B.cover.count)
    (hs : ∀ l < n, B.Guard L D C l) : B.recordAt L D i (L.cutoff n i) := by
  let K := L.cutoff n i
  let q := D.chain L.sequence L.length
  refine B.readout i _ _ _ (fun R => ∑ r ∈ Finset.range K, q.stepRow D.t D.ref R (L.time i r)) ?_
  intro a
  change ‖(B.item i a).observe (B.cover.coords i).B
    (∑ r ∈ Finset.range K, q.stepJ D.t D.ref (L.time i r),
      ∑ r ∈ Finset.range K, q.stepL D.t D.ref (L.time i r),
      ∑ r ∈ Finset.range K, q.stepLag D.t D.ref (L.time i r),
      ∑ r ∈ Finset.range K, q.stepRow D.t D.ref (B.cols i a) (L.time i r))‖ ≤ _
  rw [← (B.item i a).observe_steps (B.cover.coords i).B (Finset.range K) q D.t D.ref
    (B.cols i a) (L.time i) (B.physical i L D a) (fun _ _ => rfl)]
  have hk : K ≤ (B.slots i).card := L.cutoff_le n i
  by_cases hz : K = 0
  · rw [hz,Finset.range_zero,Finset.sum_empty,norm_zero]
    cases B.kind i a <;> exact Real.rpow_nonneg B.positive.le _
  obtain ⟨T,ω,N,A,hp,ha,hm,hpass⟩ :=
    h i (Finset.card_pos.mp ((Nat.pos_of_ne_zero hz).trans_le hk))
  have he : ∑ r ∈ Finset.range K, T.sample C a r ω =
      ∑ r ∈ Finset.range K, B.physical i L D a r := by
    refine Finset.sum_congr rfl fun r hmem => ?_
    have hr := Finset.mem_range.mp hmem
    have hu : L.time i r < n := by
      unfold K TileList.cutoff at hr
      unfold TileList.time
      omega
    exact hm.sample_eq hD ht a ⟨r,hr.trans_le hk⟩
      (safe_of_readable D ht _ (hs _ hu) a)
  rw [← he]
  exact T.partial_bound hp ha hpass a K hk

theorem Committed.verified (h : B.Committed W L D C) (hD : D.Physical E)
    (ht : D.t = level g j m)
    (hg : ∀ l ≤ L.length, (∀ k ≤ l, B.Verified L D k) → B.Guard L D C l) :
    ∀ n ≤ L.length, B.Verified L D n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    refine B.formCheckedAt L D ht n hn fun i => h.record hD ht n i ?_
    intro l hl
    exact hg l (hl.le.trans hn) fun k hk =>
      ih k (hk.trans_lt hl) (hk.trans (hl.le.trans hn))

theorem Committed.pass (h : B.Committed W L D C) (hD : D.Physical E)
    (ht : D.t = level g j m)
    (hg : ∀ l ≤ L.length, (∀ k ≤ l, B.Verified L D k) → B.Guard L D C l) :
    D.LocalPass (fun x y : S => physicalDistance d m x.val y.val) H := by
  refine ⟨L.sequence,L.length,L.fresh,L.exhausted,fun n hn => ?_⟩
  have hh : FormChecked B.cover D.ref (SplitSweep.ports ∅) (D.chain L.sequence n) :=
    h.verified hD ht hg n hn
  rw [ht]
  exact hh.checked.1

theorem match_visit (U : Anchors d m g) (jobs : Fin B.cover.count → ℕ)
    (z : Fin B.cover.count → Tape capacity) (i : Fin B.cover.count) (T : B.Play i W)
    (ω : Sample d m) (ht : D.t = level g j m)
    (hj : T.job = jobs i) (hz : ω.1 = z i) (hθ : T.θ = D.θ)
    (hl : T.initialLive = B.onEntry U i)
    (hM : T.M ω = B.incoming U i D.θ (D.full Finset.univ) D.r D.ξ)
    (hr : T.r ω = D.r)
    (hv : ∀ x ∈ T.U.order.sites, T.U.value T.active T.f T.v x ω = D.ξ (location S x)) :
    T.Matches (B.visitList U jobs z) D ω := by
  refine ⟨hθ,hl.trans (B.onEntry_eq U i _ rfl),?_,hr,?_,hv⟩
  · rw [hl,hM,B.incoming_eq U i D ht]
  · intro k
    change location S ((B.trialOrder i T.job).nextSite k.val ω.1) = _
    rw [hj,hz]
    rfl

end Anderson.Scheduling.Schedule.Replay.StageBoxes
