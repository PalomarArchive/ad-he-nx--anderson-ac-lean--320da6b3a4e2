module

public import General.ConcreteLayoutScore

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
A trial depends on the incoming denominator, the reference diagonal and
the finite list of local draws. In a frozen sign retry it factors through
a finite code even though the underlying sampling space is infinite.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes.Play
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j n : ℕ} {g H C : ℝ} {S : Finset (Torus d m)} [Nonempty ↥S]
variable {B : StageBoxes d m j g H S} {i : Fin B.cover.count} {W : Split P (rarity d)}
variable (T : B.Play i W)
variable {A : Set (Sample d m)} {ω η : Sample d m}

structure Same (ω η : Sample d m) : Prop where
  matrix : T.M ω = T.M η
  diagonal : T.r ω = T.r η
  ranks : ∀ l < T.U.order.sites.card, ω.1 (T.U.order.index l) = η.1 (T.U.order.index l)
  values : ∀ x ∈ T.U.order.sites,
    T.U.value T.active T.f T.v x ω = T.U.value T.active T.f T.v x η

namespace Same
variable {T} (h : T.Same ω η)
include h

theorem next {k : ℕ} (hk : k < T.U.order.sites.card) :
    T.U.order.nextSite k ω.1 = T.U.order.nextSite k η.1 :=
  T.U.order.next_respects _ _ _ (fun l hl => h.ranks l (hl.trans_le hk))

theorem pick {k : ℕ} (hk : k < T.U.order.sites.card) :
    T.pick k ω = T.pick k η := congrArg (location S) (h.next hk)

theorem scalar {k : ℕ} (hk : k < T.U.order.sites.card) :
    T.scalar k ω = T.scalar k η := by
  unfold Play.scalar Ports.input
  rw [h.next hk]
  exact h.values _ (T.U.order.anti η.1 (Nat.zero_le k) (T.U.order.mem _ hk _))

theorem step {k : ℕ} (hk : k < T.U.order.sites.card) :
    T.step k ω = T.step k η := by
  rw [Play.step,Play.step,h.pick hk,h.scalar hk,h.diagonal]

theorem prefix_eq {k : ℕ} (hk : k ≤ T.U.order.sites.card) :
    T.remaining k ω = T.remaining k η ∧ T.denominator k ω = T.denominator k η := by
  induction k with
  | zero => exact ⟨rfl,h.matrix⟩
  | succ k ih =>
    obtain ⟨hl,hd⟩ := ih (Nat.le_of_succ_le hk)
    rw [remaining,remaining,denominator,denominator,h.pick hk,h.step hk,hl,hd]
    exact ⟨rfl,rfl⟩

theorem state {k : ℕ} (hk : k ≤ T.U.order.sites.card) (R : Finset ↥S) :
    T.state k R ω = T.state k R η := by
  rw [Play.state,Play.state,h.diagonal,(h.prefix_eq hk).2]

theorem sample (C : ℝ) (a : B.Item i) {k : ℕ} (hk : k < T.U.order.sites.card) :
    T.sample C a k ω = T.sample C a k η := by
  unfold Play.sample Play.read
  rw [h.next hk,h.scalar hk,(h.prefix_eq hk.le).1]
  dsimp only
  rw [h.state hk.le]

theorem increment (hp : T.Ready C n) (ha : MeasurableSet[T.history 0] A)
    (a : Fin (Fintype.card (B.Item i))) (k : ℕ) :
    (T.score hp ha).increment a (k+1) ω = (T.score hp ha).increment a (k+1) η := by
  rw [T.score_increment,T.score_increment]
  split
  · rename_i hk
    exact h.sample _ _ (by rwa [T.size])
  · rfl

theorem sums (hp : T.Ready C n) (ha : MeasurableSet[T.history 0] A)
    (a : Fin (Fintype.card (B.Item i))) (k : ℕ) :
    partialSum ((T.score hp ha).increment a) k ω =
    partialSum ((T.score hp ha).increment a) k η :=
  Finset.sum_congr rfl fun l _ => h.increment hp ha a l

end Same

theorem crossing_iff (hp : T.Ready C n) (ha : MeasurableSet[T.history 0] A)
    (hM : T.M ω = T.M η) (hr : T.r ω = T.r η)
    (hrank : ∀ l < T.U.order.sites.card, ω.1 (T.U.order.index l) = η.1 (T.U.order.index l))
    (hvalue : ∀ x ∈ T.U.order.sites,
      T.U.value T.active T.f T.v x ω = T.U.value T.active T.f T.v x η) :
    ω ∈ (T.score hp ha).crossing ↔ η ∈ (T.score hp ha).crossing := by
  have hh : T.Same ω η := ⟨hM,hr,hrank,hvalue⟩
  constructor
  · rintro ⟨a,k,h⟩
    exact ⟨a,k,(hh.sums hp ha a k) ▸ h⟩
  · rintro ⟨a,k,h⟩
    exact ⟨a,k,(hh.sums hp ha a k).symm ▸ h⟩

abbrev Code :=
  (∀ l : Fin T.U.order.sites.card, Fin (capacity (T.U.order.index l.val) + 1)) ×
  (∀ x : T.U.order.sites, Fin (capacity (coin (T.aux x.val)) + 1))

def code (ω : Sample d m) : T.Code :=
  (fun l => ω.1 (T.U.order.index l.val),fun x => ω.1 (coin (T.aux x.val)))

theorem retry_iff (hp : T.Ready C n) (ha : MeasurableSet[T.history 0] A)
    (hM : T.M ω = T.M η) (hr : T.r ω = T.r η)
    (haux : ∀ x ∈ T.U.order.sites, T.active x = false) (he : T.code ω = T.code η) :
    ω ∈ (T.score hp ha).crossing ↔ η ∈ (T.score hp ha).crossing := by
  refine T.crossing_iff hp ha hM hr (fun k hk =>
    congrFun (congrArg Prod.fst he) ⟨k,hk⟩) ?_
  intro x hx
  have hu : ω.1 (coin (T.U.aux x)) = η.1 (coin (T.U.aux x)) :=
    congrFun (congrArg Prod.snd he) ⟨x,hx⟩
  simp [Ports.value,haux x hx,sign,plus,hu]
  congr 1

end Anderson.Scheduling.Schedule.Replay.StageBoxes.Play
