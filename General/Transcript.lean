module

public import General.Before

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional independence under adaptive exposure. A transcript records
each answer even when its numerical update is discarded. Restricting the
history to paths on which all questions were permitted makes every event
of that history measurable in the permitted data. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Seeds
open scoped Classical

variable {Ω J β : Type}

def onEvent (B : MeasurableSpace Ω) (E : Set Ω) (he : MeasurableSet[B] E) :
    MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[B] (A ∩ E)
  measurableSet_empty := by
    rw [empty_inter]
    exact @MeasurableSet.empty Ω B
  measurableSet_compl := by
    intro A h
    rw [show Aᶜ ∩ E = E \ (A ∩ E) by ext; simp; tauto]
    exact he.diff h
  measurableSet_iUnion := by
    intro f hf
    rw [iUnion_inter]
    exact MeasurableSet.iUnion hf

structure Transcript (Ω J β : Type) [MeasurableSpace β] where
  initial : MeasurableSpace Ω
  choose : ℕ → Ω → J
  answer : ℕ → J → Ω → β

namespace Transcript
variable [MeasurableSpace β] (T : Transcript Ω J β)

def record (n : ℕ) (ω : Ω) : β := T.answer n (T.choose n ω) ω

def learned : ℕ → MeasurableSpace Ω
  | 0 => T.initial
  | n+1 => learned n ⊔ MeasurableSpace.comap (T.record n) inferInstance

def Predictable : Prop :=
  ∀ n j, MeasurableSet[T.learned n] {ω | T.choose n ω = j}

def safe (allowed : ℕ → J → Prop) : ℕ → Set Ω
  | 0 => univ
  | n+1 => safe allowed n ∩ {ω | allowed n (T.choose n ω)}

theorem learned_mono : Monotone T.learned := by
  apply monotone_nat_of_le_succ
  intro n
  rw [learned]
  exact le_sup_left

theorem safe_restrict [Countable J] (hp : T.Predictable)
    (B : MeasurableSpace Ω) (h₀ : T.initial ≤ B) (allowed : ℕ → J → Prop)
    (ha : ∀ n j, allowed n j → Measurable[B] (T.answer n j))
    (n : ℕ) : ∀ A, MeasurableSet[T.learned n] A → MeasurableSet[B] (A ∩ T.safe allowed n) := by
  induction n with
  | zero =>
    intro A hA
    rw [safe,inter_univ]
    exact h₀ A hA
  | succ n ih =>
    let E := T.safe allowed (n+1)
    let L (j : J) := {ω | T.choose n ω = j} ∩ T.safe allowed n
    have hl (j : J) : MeasurableSet[B] (L j) := ih _ (hp n j)
    have hu : E = ⋃ j, ⋃ (_ : allowed n j), L j := by
      ext ω
      rw [mem_iUnion₂]
      constructor
      · intro h
        exact ⟨_,h.2,rfl,h.1⟩
      · rintro ⟨j,hj,hq,hs⟩
        have eq : T.choose n ω = j := hq
        subst j
        exact ⟨hs,hj⟩
    have he : MeasurableSet[B] E := by
      rw [hu]
      exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hl j
    have hprev : T.learned n ≤ onEvent B E he := by
      intro A hA
      change MeasurableSet[B] (A ∩ E)
      have hs : E ⊆ T.safe allowed n := fun _ h => h.1
      have hx := (ih A hA).inter he
      rwa [inter_assoc, inter_eq_right.mpr hs] at hx
    have hnext : MeasurableSpace.comap (T.record n) inferInstance ≤ onEvent B E he := by
      apply Measurable.comap_le
      intro A hA
      change MeasurableSet[B] (T.record n ⁻¹' A ∩ E)
      have hEq : T.record n ⁻¹' A ∩ E =
          ⋃ j, ⋃ (_ : allowed n j), (T.answer n j ⁻¹' A ∩ L j) := by
        ext ω
        rw [mem_iUnion₂]
        constructor
        · intro h
          exact ⟨_,h.2.2,h.1,rfl,h.2.1⟩
        · rintro ⟨j,hj,hv,hq,hs⟩
          have eq : T.choose n ω = j := hq
          subst j
          exact ⟨hv,hs,hj⟩
      rw [hEq]
      exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
        (hA.preimage (ha n j hj)).inter (hl j)
    rw [learned]
    exact sup_le hprev hnext

theorem selected [Countable J] (hp : T.Predictable)
    (B : MeasurableSpace Ω) (h₀ : T.initial ≤ B) (allowed : ℕ → J → Prop)
    (ha : ∀ n j, allowed n j → Measurable[B] (T.answer n j))
    (n : ℕ) (E : Set Ω) (he : MeasurableSet[T.learned n] E) (hs : E ⊆ T.safe allowed n)
    (A : Set Ω) (hA : MeasurableSet[T.learned n] A) :
    MeasurableSet[B] (A ∩ E) := by
  have h := T.safe_restrict hp B h₀ allowed ha n _ (hA.inter he)
  rwa [inter_assoc, inter_eq_left.mpr hs] at h

end Transcript

namespace Split
variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι]

def available (i : ι) (k : ℕ) : MeasurableSpace (Experiment α ι) where
  MeasurableSet' := Before i k
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ => @MeasurableSet.empty Stream (past k)⟩
  measurableSet_compl := fun _ h => ⟨h.1.compl,fun z => (h.2 z).compl⟩
  measurableSet_iUnion := by
    intro f hf
    refine ⟨MeasurableSet.iUnion fun n => (hf n).1,fun z => ?_⟩
    change MeasurableSet[past k] ((fun u => insertStream i (z,u)) ⁻¹' ⋃ n, f n)
    rw [preimage_iUnion]
    exact MeasurableSet.iUnion fun n => (hf n).2 z

theorem available_seed (i : ι) (k : ℕ) :
    @Measurable _ _ (available (α := α) i k) (past k) (seeds i) :=
  fun _ h => before_seed i h

theorem available_other (i j : ι) (h : j ≠ i) (k : ℕ) :
    Measurable[available i k] (fun ω : Experiment α ι => ω.2 j) :=
  fun _ hb => before_other i j h k hb

theorem available_scheduler (i : ι) (k : ℕ) :
    Measurable[available i k] (fun ω : Experiment α ι => ω.1) := by
  intro B hB
  refine ⟨hB.preimage measurable_fst,fun z => ?_⟩
  have h : Measurable[past k] (fun _ : Stream => z.1.1.1) := measurable_const
  exact hB.preimage h

end Split
end Anderson
