module

public import General.ConcreteLayoutScore
public import General.ConcreteContinuationScreen

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Comparison between a measurable trial starting from an incoming matrix
and the actual physical deletion chain. This comparison is deterministic
and applies to a different sample for every committed tile.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j n : ℕ} {g H C E : ℝ} {S : Finset (Torus d m)}
variable {B : StageBoxes d m j g H S} {i : Fin B.cover.count}

theorem time_lt {L : TileList B.slots} {k : ℕ} (hk : k < (B.slots i).card) :
    L.time i k < L.length :=
  L.time_lt i (hk.trans_le ((Finset.card_le_univ _).trans (Nat.le_succ _)))

theorem time_next (L : TileList B.slots) (i : Fin B.cover.count) (k : ℕ) :
    L.time i (k+1) = L.time i k + 1 := by
  unfold TileList.time
  omega

theorem entry_kept (L : TileList B.slots) (i : Fin B.cover.count) (k : Fin (B.slots i).card) :
    L.next i k ∈ kept L.sequence (L.time i k.val) :=
  (mem_kept _ _ _).mpr (L.fresh _ (time_lt k.isLt) _ (L.time_sequence i k))

theorem safe_of_readable (D : SplitSweep ↥S) (ht : D.t = level g j m) (R : Finset ↥S)
    (h : D.Readable (dist := fun x y => physicalDistance d m x.val y.val)
      B.cover (pull S (Data.lattice d m)) C R) (a : B.Item i) :
    B.safe i C a R (D.current R) := by
  have hh := h i (B.item i a) (B.cols i a)
  unfold SplitSweep.portDual at hh
  simp only [ht] at hh
  exact hh

namespace Play
variable [Nonempty ↥S] {W : Split P (rarity d)} (T : B.Play i W)

structure Matches (L : TileList B.slots) (D : SplitSweep ↥S) (ω : Sample d m) : Prop where
  fraction : T.θ = D.θ
  live : T.initialLive = kept L.sequence (L.time i 0)
  matrix : T.M ω = D.full T.initialLive
  diagonal : T.r ω = D.r
  order : ∀ k : Fin (B.slots i).card, T.pick k.val ω = L.next i k
  value : ∀ x ∈ T.U.order.sites, T.U.value T.active T.f T.v x ω = D.ξ (location S x)

namespace Matches
variable {T} {ω : Sample d m} {L : TileList B.slots} {D : SplitSweep ↥S}
variable (h : T.Matches L D ω)
include h

theorem scalar (k : Fin (B.slots i).card) :
    T.scalar k.val ω = D.ξ (L.next i k) := by
  rw [← h.order k]
  exact h.value _ (T.U.order.anti ω.1 (Nat.zero_le k.val)
    (T.U.order.mem _ (by rw [T.size]; exact k.isLt) _))

theorem step (hD : D.Physical E) (ht : D.t = level g j m) (k : Fin (B.slots i).card) :
    T.step k.val ω = D.jump (L.next i k) := by
  rw [Play.step,hD.jump_eq,h.fraction,h.scalar k,h.order k,h.diagonal,ht]

theorem prefix_eq (hD : D.Physical E) (ht : D.t = level g j m)
    {k : ℕ} (hk : k ≤ (B.slots i).card) :
    T.remaining k ω = kept L.sequence (L.time i k) ∧
    T.denominator k ω = D.full (kept L.sequence (L.time i k)) := by
  induction k with
  | zero => exact ⟨h.live,h.matrix.trans (congrArg _ h.live)⟩
  | succ k ih =>
    let l : Fin (B.slots i).card := ⟨k,hk⟩
    obtain ⟨hl,hm⟩ := ih (Nat.le_of_succ_le hk)
    have he := L.time_sequence i l
    change L.sequence (L.time i k) = some (L.next i l) at he
    have hc : kept L.sequence (L.time i (k+1)) =
        (kept L.sequence (L.time i k)).erase (L.next i l) := by
      rw [time_next,kept,he]
    rw [remaining,denominator,hl,hm,hc,hD.erase_eq (entry_kept L i l)]
    have ho : T.pick k ω = L.next i l := h.order l
    have hs : T.step k ω = D.jump (L.next i l) := h.step hD ht l
    rw [ho,hs]
    exact ⟨rfl,rfl⟩

theorem state_at (hD : D.Physical E) (ht : D.t = level g j m)
    {k : ℕ} (hk : k ≤ (B.slots i).card) :
    T.state k (kept L.sequence (L.time i k)) ω = D.current (kept L.sequence (L.time i k)) := by
  let R := kept L.sequence (L.time i k)
  have he (b : Bool) : T.weight b = D.weight b := by rw [weight,h.fraction]; rfl
  change T.state k R ω = D.current R
  have hex : ∀ a b : S45.State (SplitSweep.ports R), a.g = b.g → a.r = b.r → a = b := by
    rintro ⟨_,_⟩ ⟨_,_⟩ h₁ h₂
    exact congrArg₂ S45.State.mk h₁ h₂
  apply hex
  · ext x y : 1
    change (T.weight x.val.2 : ℂ) * T.weight y.val.2 *
      (T.denominator k ω)⁻¹ x.val.1 y.val.1 = (D.live R).g x.val y.val
    rw [D.entry x.property y.property,he,he,(h.prefix_eq hD ht hk).2]
  · funext x
    change (T.weight x.val.2 : ℂ)^2 * T.r ω x.val.1 = D.ref x.val
    rw [he,h.diagonal]
    rfl

theorem sample_eq (hD : D.Physical E) (ht : D.t = level g j m)
    (a : B.Item i) (k : Fin (B.slots i).card)
    (hs : B.safe i C a (kept L.sequence (L.time i k.val))
      (D.current (kept L.sequence (L.time i k.val)))) :
    T.sample C a k.val ω = B.physical i L D a k.val := by
  unfold sample read
  rw [(h.prefix_eq hD ht k.isLt.le).1]
  dsimp only
  rw [h.state_at hD ht k.isLt.le,h.scalar k]
  have hx : ordinarySite S (T.U.order.nextSite k.val ω.1) =
      SplitSweep.ordinaryEmb ↥S (L.next i k) :=
    congrArg (SplitSweep.ordinaryEmb ↥S) (h.order k)
  rw [hx]
  have hr := hD.read (B.item i a) (B.cover.coords i).B L.fresh (B.cols i a)
    (time_lt k.isLt) (L.time_sequence i k) (B.energyAt _) (And.intro hs trivial)
  exact (congrArg (fun t => (B.view i a (kept L.sequence (L.time i k.val))).value t
    (D.current (kept L.sequence (L.time i k.val))) (SplitSweep.ordinaryEmb ↥S (L.next i k))
    (B.safe i C a (kept L.sequence (L.time i k.val))
      (D.current (kept L.sequence (L.time i k.val))) ∧ True) (D.ξ (L.next i k))) ht.symm).trans hr

end Matches
end Play
end Anderson.Scheduling.Schedule.Replay.StageBoxes
