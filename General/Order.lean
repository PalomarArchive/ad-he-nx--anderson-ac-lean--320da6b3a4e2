module

public import General.RankSource
public import General.RankPick

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A random permutation by sequential sampling without replacement.
The ranks used by this block may be interleaved with other independent
coordinates of the scheduling tape. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Set

variable {b : ℕ → ℕ} {I : Type} [DecidableEq I] [Fintype I] [Nonempty I]

structure Order (b : ℕ → ℕ) (I : Type) where
  sites : Finset I
  index : ℕ → ℕ
  injective : Function.Injective index
  length : ∀ k < sites.card, b (index k) + 1 = sites.card - k

namespace Order
variable (O : Order b I)

def rem : ℕ → Tape b → Finset I
  | 0, _ => O.sites
  | k+1, z => (rem k z).erase (pick (rem k z) (z (O.index k)))

def nextSite (k : ℕ) (z : Tape b) : I := pick (O.rem k z) (z (O.index k))

theorem succ (k : ℕ) (z : Tape b) :
    O.rem (k+1) z = (O.rem k z).erase (O.nextSite k z) := by rw [rem,nextSite]

theorem card (k : ℕ) (hk : k ≤ O.sites.card) (z : Tape b) :
    (O.rem k z).card = O.sites.card - k := by
  induction k with
  | zero => simp [rem]
  | succ k ih =>
    have hh := ih (by omega)
    have he := hh.trans (O.length k hk).symm
    rw [succ,nextSite,Finset.card_erase_of_mem (pick_mem he _),hh]
    omega

theorem mem (k : ℕ) (hk : k < O.sites.card) (z : Tape b) :
    O.nextSite k z ∈ O.rem k z :=
  pick_mem ((O.card k hk.le z).trans (O.length k hk).symm) _

theorem anti (z : Tape b) : Antitone (fun k => O.rem k z) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [O.succ]
  exact Finset.erase_subset _ _

theorem no_repeat {k l : ℕ} (h : k < l) (hl : l < O.sites.card) (z : Tape b) :
    O.nextSite l z ≠ O.nextSite k z := by
  have hh : O.nextSite l z ∈ O.rem (k+1) z := O.anti z h (O.mem l hl z)
  rw [O.succ] at hh
  exact (Finset.mem_erase.mp hh).1

theorem exhausted (z : Tape b) : O.rem O.sites.card z = ∅ :=
  Finset.card_eq_zero.mp (by rw [O.card _ le_rfl,Nat.sub_self])

def prefixRanks (k : ℕ) (z : Tape b) : (l : Fin k) → Fin (b (O.index l.val) + 1) :=
  fun l => z (O.index l.val)

theorem respects {k : ℕ} {x y : Tape b}
    (h : ∀ l < k, x (O.index l) = y (O.index l)) : O.rem k x = O.rem k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := ih (fun l hl => h l (by omega))
    rw [O.succ,O.succ,nextSite,nextSite,he,h k (by omega)]

theorem meas_by_ranks (k : ℕ) {β : Type} (f : Tape b → β)
    (hf : ∀ x y, (∀ l < k, x (O.index l) = y (O.index l)) → f x = f y) :
    @Measurable _ β inferInstance ⊤ f := by
  have hm : Measurable (O.prefixRanks k) := Measurable.of_eval
    (fun l => measurable_pi_apply (O.index l.val))
  intro B _
  have he : f ⁻¹' B = O.prefixRanks k ⁻¹' (O.prefixRanks k '' (f ⁻¹' B)) := by
    ext x
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,he⟩
      have hh := hf y x (fun l hl => congrFun he ⟨l,hl⟩)
      change f x ∈ B
      rw [← hh]
      exact hy
  rw [he]
  exact hm (Set.toFinite _).measurableSet

theorem rem_meas (k : ℕ) :
    @Measurable _ (Finset I) inferInstance ⊤ (O.rem k) :=
  O.meas_by_ranks k _ (fun _ _ h => O.respects h)

theorem next_meas (k : ℕ) : @Measurable _ I inferInstance ⊤ (O.nextSite k) := by
  refine O.meas_by_ranks (k+1) _ ?_
  intro x y he
  rw [nextSite,nextSite,O.respects (k := k) (x := x) (y := y) (fun l hl => he l (by omega)),
    he k (by omega)]

end Order
end Anderson.Scheduling
