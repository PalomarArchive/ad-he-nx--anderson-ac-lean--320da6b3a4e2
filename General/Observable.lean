module

public import General.OpenStreams

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Events determined by observable data. In particular a Borel predicate of an
entire tile may be checked after its final slot without keeping any later
ordering draws or unused stream coordinates.
-/
noncomputable section
namespace Anderson.Scheduling
open Scales Split MeasureTheory Function Set OAI.Anderson Seeds

variable {d m i l : ℕ} {g : ℝ} {S T : Torus d m → ℕ → Prop}

private def pad (n : ℕ) (u : (Finset.range n) → ℝ) : Stream :=
  fun i => if h : i ∈ Finset.range n then u ⟨i,h⟩ else 0

private theorem pad_meas (n : ℕ) : Measurable (pad n) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ Finset.range n
  · simpa only [pad,dif_pos h] using (measurable_pi_apply (⟨i,h⟩ : ↥(Finset.range n))
      (X := fun _ => ℝ))
  · simp only [pad,dif_neg h]
    exact measurable_const

private theorem truncate_iff {n : ℕ} {B : Set Stream} (h : MeasurableSet[past n] B)
    (u : Stream) : pad n (first n u) ∈ B ↔ u ∈ B := by
  obtain ⟨R,_,rfl⟩ := past_iff.mp h
  have he : first n (pad n (first n u)) = first n u := by
    funext j
    simp [first,pad,j.property]
  simp only [mem_preimage,he]

namespace info

def Same (M : MeasurableSpace (Sample d m)) (ω τ : Sample d m) : Prop :=
  ∀ A, MeasurableSet[M] A → (ω ∈ A ↔ τ ∈ A)

theorem Same.apply {M : MeasurableSpace (Sample d m)} {ω τ : Sample d m}
    (h : Same M ω τ) {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : Sample d m → Y} (hf : Measurable[M] f) : f ω = f τ :=
  (h _ (hf (measurableSet_singleton (f τ)))).mpr rfl

theorem determined {A : Set (Sample d m)} (ha : MeasurableSet A)
    (h : ∀ ω τ, Same (info g i S) ω τ → (ω ∈ A ↔ τ ∈ A)) :
    MeasurableSet[info g i S] A := by
  refine ⟨ha,fun x n hs => ⟨ha,fun z => ?_⟩,?_,?_⟩
  · let f := fun u : Stream => insertStream x (z,u)
    have hf : Measurable f := by
      have hh : Measurable (fun u : Stream => (z.1.1.2,z.1.2,z.2,u)) :=
        measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact (measurable_const (a := z.1.1.1)).prodMk ((replace_meas x).comp hh)
    refine past_iff.mpr ⟨(f ∘ pad n) ⁻¹' A,ha.preimage (hf.comp (pad_meas _)),?_⟩
    ext u
    exact h _ _ (fun R hR => truncate_iff ((hR.2.1 x n hs).2 z) u)
  · intro a ha s k u v
    ext ω
    exact h _ _ (fun R hR => Set.ext_iff.mp (hR.2.2.1 a ha s k u v) ω)
  · intro a ha k
    ext ω
    exact h _ _ (fun R hR => Set.ext_iff.mp (hR.2.2.2 a ha k) ω)

theorem read_coin {a : ℕ} (ha : a < i) (k : ℕ) :
    Measurable[info g i S] fun ω => ω.1 (coin (Nat.pair a k)) := by
  intro B hB
  have hh : Measurable (fun ω : Sample d m => ω.1 (coin (Nat.pair a k))) :=
    (measurable_pi_apply _).comp measurable_fst
  have hm := hh hB
  refine ⟨hm,fun x n _ => ⟨hm,fun z => ?_⟩,?_,?_⟩
  · exact (@measurable_const _ _ _ (past n) (z.1.1.1 (coin (Nat.pair a k)))) hB
  · intro b hb r u v w
    have hne : coin (Nat.pair a k) ≠ rankAt d m g b r u := by
      intro he
      have hh := (slotCode_eq.mp he).2.1
      unfold laterNumber at hh
      omega
    ext ω
    simp [exchange,transposeRank,permutations,hne]
  · intro b hb r
    have hne : coin (Nat.pair a k) ≠ coin (Nat.pair b r) :=
      fun h => (ha.trans_le hb).ne (Nat.pair_eq_pair.mp (coin_injective h)).1
    ext ω
    simp [flip,exchange,transposeRank,permutations,hne]

theorem read_sign {a : ℕ} (ha : a < i) (k : ℕ) (v : ℝ) :
    Measurable[info g i S] (sign (Nat.pair a k) v) := by
  let : MeasurableSpace (Sample d m) := info g i S
  have hh : MeasurableSet (plus (ι := Torus d m) (Nat.pair a k)) :=
    (measurableSet_singleton (sides (Nat.pair a k) 0)).preimage (read_coin (S := S) (g := g) ha k)
  exact Measurable.ite hh measurable_const measurable_const

theorem ordinary {P : Law} (W : Split P (rarity d)) (x : Torus d m)
    (h : ∀ n, S x n → l < n) :
    Measurable[info g i S] fun ω => W.reveal.ordinary g (height g m) l (seeds x ω) := by
  apply read_seed x (measurable_const.mul (W.reveal.step_input _).measurable)
  intro n hn
  let : MeasurableSpace Stream := past n
  exact measurable_const.mul (((W.reveal.adapted (l+1)).mono (past_mono (h n hn)) le_rfl).sub
    ((W.reveal.adapted l).mono (past_mono (h n hn).le) le_rfl))

end info
end Anderson.Scheduling
