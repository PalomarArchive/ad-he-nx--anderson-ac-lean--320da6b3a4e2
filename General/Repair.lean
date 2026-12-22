module

public import General.Gates
public import General.RetryIndex

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Repairing a rejected ordinary tile. With entry data frozen, use the
unconditional monitor bound on a fresh probability space. For fixed
finite tiles only finitely many rank and sign records are possible.
Enumerating them yields a measurable successful replacement as a
function of the entry data. It requires no additional read of an
already exposed stream.
-/
noncomputable section
namespace Anderson.Scheduling
open Scales Split MeasureTheory Function Set OAI.Anderson AndersonAC.AgentS45
open scoped Classical

variable {P : Law} {d m D n : ℕ} {g H : ℝ} {W : Split P (rarity d)}

def CanRepair (W : Split P (rarity d)) (D : ℕ) (g H : ℝ) : Prop :=
  ∀ m n : ℕ, ∀ T : LaterScore W D H g n m univ ∅, ∃ ω, ω ∉ T.crossing

theorem canRepair (W : Split P (rarity d)) (D : ℕ) (hH : 1 ≤ H) :
    ∃ t > 0, ∀ g, 0 < g → g < t → CanRepair W D g H := by
  obtain ⟨t,ht,hb⟩ := W.partitioned_bound D hH
  refine ⟨t,ht,?_⟩
  intro g hg hs m n T
  have hc : 4*(eta/4) ≤ eta := by linarith
  have h := hb g hg hs _ hc m n _ (ranks capacity) univ T.crossing
    (single_cover W MeasurableSet.univ
      (T.detect T.retained (B := T.crossing) inter_subset_right).swept)
  have he : AndersonAC.S78.birthBound (eta/4) n < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  by_contra! hfail
  rw [eq_univ_of_forall hfail,inter_univ,probReal_univ,one_mul] at h
  exact he.not_ge h

namespace Repair

/-- All information needed to replay an entire permutation with dummy signs. -/
def code {N : ℕ} (U : Ports (Fin N) (Torus d m)) (ω : Sample d m) :=
  (U.order.prefixRanks U.order.sites.card ω.1,
    fun i : Fin N => ω.1 (coin (U.aux i)))

variable {N : ℕ} [NeZero N] (U : Ports (Fin N) (Torus d m)) {ω τ : Sample d m}

theorem same_order (h : code U ω = code U τ) {l : ℕ} (hl : l < U.order.sites.card) :
    U.order.nextSite l ω.1 = U.order.nextSite l τ.1 := by
  apply U.order.next_respects
  intro k hk
  exact congrFun (congrArg Prod.fst h) (⟨k,by omega⟩ : Fin U.order.sites.card)

omit [NeZero N] in
theorem same_sign (h : code U ω = code U τ) (i : Fin N) (v : ℝ) :
    sign (U.aux i) v ω = sign (U.aux i) v τ := by
  have he : ω.1 (coin (U.aux i)) = τ.1 (coin (U.aux i)) :=
    congrFun (congrArg Prod.snd h) i
  simp only [sign,plus,mem_setOf_eq,he]

/-- Measurable choice from finite observations. No measurable structure on
the sample used in the auxiliary experiment is required. -/
theorem select {X Ω K : Type} [MeasurableSpace X] [Nonempty Ω] [Finite K]
    (c : Ω → K) (F : X → Ω → Prop)
    (hF : ∀ ω, MeasurableSet {x | F x ω})
    (hc : ∀ x ω τ, c ω = c τ → (F x ω ↔ F x τ))
    (h : ∀ x, ∃ ω, ¬F x ω) :
    ∃ z : ℕ → Ω, ∃ index : X → ℕ, Measurable index ∧ ∀ x, ¬ F x (z (index x)) := by
  haveI : Nonempty (Set.range c) := ⟨⟨c (Classical.arbitrary Ω),mem_range_self _⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (Set.range c)
  let z : ℕ → Ω := fun n => (e n).property.choose
  let A (n : ℕ) := {x | F x (z n)}
  have hgood (x : X) : ∃ n, x ∉ A n := by
    obtain ⟨ω,hω⟩ := h x
    obtain ⟨n,hn⟩ := he ⟨c ω,mem_range_self ω⟩
    have hh : c (z n) = c ω :=
      ((e n).property.choose_spec).trans (congrArg Subtype.val hn)
    exact ⟨n,mt (hc x _ _ hh).mp hω⟩
  refine ⟨z,fun x => Nat.find (hgood x),measurable_find hgood (fun n => (hF (z n)).compl),
    fun x => Nat.find_spec (hgood x)⟩

omit [NeZero N] in
theorem selected {X : Type} [MeasurableSpace X] (h : CanRepair W D g H)
    (T : X → LaterScore W D H g n m univ ∅)
    (hF : ∀ ω, MeasurableSet {x | ω ∈ (T x).crossing})
    (he : ∀ x ω τ, code U ω = code U τ → (ω ∈ (T x).crossing ↔ τ ∈ (T x).crossing)) :
    ∃ z : ℕ → Sample d m, ∃ index : X → ℕ, Measurable index ∧
      ∀ x, z (index x) ∉ (T x).crossing :=
  select (code U) (fun x ω => ω ∈ (T x).crossing) hF he (fun x => h m n (T x))

end Repair
end Anderson.Scheduling
