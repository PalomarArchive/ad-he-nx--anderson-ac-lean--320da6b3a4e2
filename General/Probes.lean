module

public import General.Transcript
public import General.Adaptive
public import General.Gated

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Site queries for the preliminary, ordinary and clearing passes.
At a fixed site the history can contain the tag and any previously
queried seed. Other sites and independent scheduling data are unrestricted. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds Filter
open scoped ENNReal

inductive Probe (ι : Type) where
  | tag (i : ι)
  | terminal (i : ι)
  | digit (i : ι) (n : ℕ)
  | stream (i : ι)
  deriving Countable

namespace Probe
variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι]

abbrev Answer := ℝ ⊕ Stream

def observe : Probe ι → Experiment α ι → Answer
  | tag j, ω => Sum.inl (ω.2 j).1
  | terminal j, ω => Sum.inl (ω.2 j).2.1
  | digit j n, ω => Sum.inl (seeds j ω n)
  | stream j, ω => Sum.inr (seeds j ω)

def allowed (i : ι) (k : ℕ) : Probe ι → Prop
  | tag _ => True
  | terminal _ => True
  | digit j n => j ≠ i ∨ n < k
  | stream j => j ≠ i

theorem observe_meas (q : Probe ι) : Measurable (observe (α := α) q) := by
  cases q with
  | tag j => exact measurable_inl.comp (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
  | terminal j => exact measurable_inl.comp (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)))
  | digit j n => exact measurable_inl.comp ((measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))))
  | stream j => exact measurable_inr.comp (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)))

theorem see_tag (i : ι) (k : ℕ) : Measurable[available i k] (observe (α := α) (tag i)) := by
  intro B hB
  refine ⟨hB.preimage (observe_meas _), fun z => ?_⟩
  have hm : Measurable[past k] (fun _ : Stream => (Sum.inl z.1.2 : Answer)) := measurable_const
  simpa only [observe,insertStream,replace,ite_true,mem_preimage,mem_ofPred_eq,preimage] using hB.preimage hm

theorem see_terminal (i : ι) (k : ℕ) :
    Measurable[available i k] (observe (α := α) (terminal i)) := by
  intro B hB
  refine ⟨hB.preimage (observe_meas _), fun z => ?_⟩
  have hm : Measurable[past k] (fun _ : Stream => (Sum.inl z.2 : Answer)) := measurable_const
  simpa only [observe,insertStream,replace,ite_true,mem_preimage,mem_ofPred_eq,preimage] using hB.preimage hm

theorem permitted (i : ι) (k : ℕ) (q : Probe ι) (h : allowed i k q) :
    Measurable[available i k] (observe (α := α) q) := by
  cases q with
  | tag j =>
    by_cases hj : j = i
    · subst j; exact see_tag i k
    · exact measurable_inl.comp (measurable_fst.comp (available_other i j hj k))
  | terminal j =>
    by_cases hj : j = i
    · subst j; exact see_terminal i k
    · exact measurable_inl.comp (measurable_fst.comp (measurable_snd.comp (available_other i j hj k)))
  | digit j n =>
    by_cases hj : j = i
    · subst j
      have hn : n < k := Or.resolve_left h (not_not.mpr rfl)
      have hd : Measurable[past k] (fun u : Stream => u n) :=
        (past_eval n).mono (past_mono hn) le_rfl
      exact measurable_inl.comp (hd.comp (available_seed i k))
    · exact measurable_inl.comp ((measurable_pi_apply n).comp
        (measurable_snd.comp (measurable_snd.comp (available_other i j hj k))))
  | stream j => exact measurable_inr.comp (measurable_snd.comp (measurable_snd.comp (available_other i j h k)))

def protocol (choose : ℕ → Experiment α ι → Probe ι) :
    Transcript (Experiment α ι) (Probe ι) Answer where
  initial := MeasurableSpace.comap Prod.fst inferInstance
  choose := choose
  answer := fun _ q => observe q

variable (choose : ℕ → Experiment α ι → Probe ι)

theorem learned_le (n : ℕ) (hp : (protocol choose).Predictable) [Countable ι] :
    (protocol choose).learned n ≤ (inferInstance : MeasurableSpace (Experiment α ι)) := by
  induction n with
  | zero => exact measurable_fst.comap_le
  | succ n ih =>
    change ((protocol choose).learned n ⊔ MeasurableSpace.comap ((protocol choose).record n) inferInstance) ≤ _
    refine sup_le ih (Measurable.comap_le ?_)
    intro B hB
    let E (q) := {ω | choose n ω = q} ∩ (observe q ⁻¹' B)
    have he : (protocol choose).record n ⁻¹' B = ⋃ q, E q := by
      ext ω
      rw [mem_iUnion]
      constructor
      · intro h
        exact ⟨_,rfl,h⟩
      · rintro ⟨q,hq,h⟩
        have h' : choose n ω = q := hq
        subst q
        exact h
    rw [he]
    exact MeasurableSet.iUnion fun q => (ih _ (hp n q)).inter (hB.preimage (observe_meas q))

theorem fresh [Countable ι] (hp : (protocol choose).Predictable)
    (n : ℕ) (i : ι) (k : ℕ) (E : Set (Experiment α ι))
    (he : MeasurableSet[(protocol choose).learned n] E)
    (hs : E ⊆ (protocol choose).safe (fun _ => allowed i k) n)
    (A : Set (Experiment α ι)) (ha : MeasurableSet[(protocol choose).learned n] A) :
    Before i k (A ∩ E) :=
  (protocol choose).selected hp (available i k) (available_scheduler i k).comap_le
    (fun _ => allowed i k) (fun _ => permitted i k) n E he hs A ha

variable [Fintype ι] {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem fresh_moment (hp : (protocol choose).Predictable) (n : ℕ) (i : ι) (k : ℕ)
    (E : Set (Experiment α ι)) (he : MeasurableSet[(protocol choose).learned n] E)
    (hs : E ⊆ (protocol choose).safe (fun _ => allowed i k) n)
    {f : Stream → ℝ} {c : ℝ} (hf : Integrable f streamLaw)
    (hc : streamLaw[f | past k] =ᵐ[streamLaw] fun _ => c) :
    (W.random Q ι)[E.indicator (fun ω => f (seeds i ω)) | (protocol choose).learned n]
      =ᵐ[W.random Q ι] E.indicator (fun _ => c) := by
  have h := W.conditional_mask Q (learned_le choose n hp)
    (fresh choose hp n i k E he hs) hf hc
  have hi : Integrable (E.indicator (fun _ => (1:ℝ))) (W.random Q ι) :=
    (integrable_const _).indicator (learned_le choose n hp E he)
  rw [condExp_of_stronglyMeasurable (learned_le choose n hp)
    (stronglyMeasurable_const.indicator he) hi] at h
  refine h.trans (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ E <;> simp [hω]

end Probe
end Anderson.Split
