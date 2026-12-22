module

public import General.PortStart

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The information available while assigning later jobs. A stream that
was exposed and then rolled back is removed from the list of fresh
streams. Ordered ranks and signs have disjoint addresses at every job.
-/
noncomputable section
namespace Anderson.Scheduling
open Scales Split MeasureTheory Function Set OAI.Anderson Seeds

variable {d m i l : ℕ} {g : ℝ} {S T : Torus d m → ℕ → Prop}

/-- Sign number j on the tape for job i. -/
def auxAt (i N : ℕ) : Fin N ↪ ℕ where
  toFun x := Nat.pair i x.val
  inj' _ _ h := Fin.ext (Nat.pair_eq_pair.mp h).2

def rankAt (d m : ℕ) (g : ℝ) (i s k : ℕ) :=
  slotCode s (laterNumber d m g i) k

/-- S x n means that a section in x must leave the tail from n onwards
unread. This includes arbitrary restrictions on the other sites. -/
@[instance_reducible]
def info (g : ℝ) (i : ℕ) (S : Torus d m → ℕ → Prop) : MeasurableSpace (Sample d m) where
  MeasurableSet' A := MeasurableSet A ∧
    (∀ x n, S x n → Before x n A) ∧
    (∀ a, i ≤ a → ∀ s k, ∀ u v : Fin (capacity (rankAt d m g a s k)+1),
      exchange (rankAt d m g a s k) u v ⁻¹' A = A) ∧
    (∀ a, i ≤ a → ∀ k, flip (Nat.pair a k) ⁻¹' A = A)
  measurableSet_empty := ⟨MeasurableSet.empty,
    fun _ n _ => ⟨MeasurableSet.empty,fun _ => @MeasurableSet.empty _ (past n)⟩,
    fun _ _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  measurableSet_compl := by
    intro A h
    exact ⟨h.1.compl,fun x n hs => ⟨h.1.compl,fun z => ((h.2.1 x n hs).2 z).compl⟩,
      fun a ha s k u v => by rw [preimage_compl,h.2.2.1 a ha s k u v],
      fun a ha k => by rw [preimage_compl,h.2.2.2 a ha k]⟩
  measurableSet_iUnion := by
    intro f h
    have hm := MeasurableSet.iUnion (fun j => (h j).1)
    refine ⟨hm,fun x n hs => ⟨hm,fun z => ?_⟩,?_,?_⟩
    · simp only [mem_iUnion,Set.ofPred_exists]
      exact MeasurableSet.iUnion fun j => ((h j).2.1 x n hs).2 z
    · intro a ha s k u v
      rw [preimage_iUnion]
      exact congrArg iUnion (funext fun j => (h j).2.2.1 a ha s k u v)
    · intro a ha k
      rw [preimage_iUnion]
      exact congrArg iUnion (funext fun j => (h j).2.2.2 a ha k)

namespace info

theorem ambient : info g i S ≤ (inferInstance : MeasurableSpace (Sample d m)) :=
  fun _ ha => ha.1

theorem weaken (hil : i ≤ l)
    (h : ∀ x n, T x n → ∃ k ≤ n, S x k) : info g i S ≤ info g l T := by
  intro A hA
  refine ⟨hA.1,?_,fun a ha => hA.2.2.1 a (hil.trans ha),fun a ha => hA.2.2.2 a (hil.trans ha)⟩
  intro x n hn
  obtain ⟨k,hk,hS⟩ := h x n hn
  exact (hA.2.1 x k hS).mono hk

theorem start (hd : 1 ≤ d) (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m) (b : ℕ) :
    blocks d m g b ≤ info g i S := by
  intro A h
  refine ⟨(blocks d m g).le b _ h,fun x n _ => untouched_stream h x n,?_,
    fun _ _ _ => unused_sign hd hn hm h _⟩
  intro a _ s k u v
  refine untouched_exchange h (fun j l he => ?_) u v
  have he' : number j = laterNumber d m g a := (slotCode_eq.mp he).2.1
  have hh : number j < Fintype.card (Block d m g) := (Fintype.equivFin _ j).isLt
  unfold laterNumber at he'
  omega

theorem entry {N : ℕ} [NeZero N] (B : Finset (Fin N)) (e : Fin N ↪ Torus d m)
    (p : Fin N → Bool) (n : ℕ) (h : ∀ x ∈ B, p x = true → S (e x) n) :
    info g i S ≤ (reserve d m g i B e (auxAt i N) p).history n 0 := by
  intro A ha
  refine ⟨ha.1,fun k _ u v => ha.2.2.1 i le_rfl B.card k u v,?_,?_⟩
  · intro x z hx hp
    exact (ha.2.1 _ _ (h x hx hp)).2 z
  · intro x ω _
    exact Set.ext_iff.mp (ha.2.2.2 i le_rfl x.val) ω

theorem read_seed (x : Torus d m) {Y : Type} [MeasurableSpace Y]
    {f : Stream → Y} (hf : Measurable f)
    (h : ∀ n, S x n → Measurable[past n] f) :
    Measurable[info g i S] fun ω => f (seeds x ω) := by
  intro B hB
  have ht : Measurable (fun ω : Sample d m => f (seeds x ω)) := by
    apply hf.comp
    unfold seeds
    fun_prop
  refine ⟨ht hB,?_,fun _ _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  intro y n hs
  by_cases he : x = y
  · subst y
    exact before_seed x (h n hs hB)
  · exact before_other y x he n (hB.preimage (hf.comp (measurable_snd.comp measurable_snd)))

theorem read_rank {a : ℕ} (ha : a < i) (s k : ℕ) :
    Measurable[info g i S] fun ω => ω.1 (rankAt d m g a s k) := by
  intro B hB
  have hh : Measurable (fun ω : Sample d m => ω.1 (rankAt d m g a s k)) :=
    (measurable_pi_apply _).comp measurable_fst
  have hm := hh hB
  refine ⟨hm,fun x n _ => ⟨hm,fun z => ?_⟩,?_,?_⟩
  · exact (@measurable_const _ _ _ (past n) (z.1.1.1 (rankAt d m g a s k))) hB
  · intro b hb r u v w
    have hne : rankAt d m g a s k ≠ rankAt d m g b r u := by
      intro he
      have hh := (slotCode_eq.mp he).2.1
      unfold laterNumber at hh
      omega
    ext ω
    simp [exchange,transposeRank,permutations,hne]
  · intro b hb r
    have hne : rankAt d m g a s k ≠ coin (Nat.pair b r) := by
      intro he
      have hh := (slotCode_eq.mp he).2.1
      unfold laterNumber at hh
      omega
    ext ω
    simp [flip,exchange,transposeRank,permutations,hne]

end info
end Anderson.Scheduling
