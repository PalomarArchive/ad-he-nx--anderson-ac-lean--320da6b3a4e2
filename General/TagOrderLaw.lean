module

public import General.TagFiltration

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional order of the next trial site and measurability of the
tagged mark that becomes available when the rank has been consumed. -/
noncomputable section
namespace Anderson.Scheduling.Order
open MeasureTheory Set Split Seeds

variable {b : ℕ → ℕ} {I ι : Type} [DecidableEq I] [Fintype I] [Nonempty I]
variable [DecidableEq ι] [Fintype ι] (O : Order b I) (e : I ↪ ι)
variable {P : Law} {p : ℝ} (W : Split P p)

theorem conditional_choice {R : Set (Trial b ι)} (hR : MeasurableSet[O.tagFiltration e 0] R)
    (hp : 0 < (W.random (ranks b) ι).real R) (k : ℕ) (hk : k < O.sites.card)
    (run : Trial b ι → Bool) (hr : @Measurable _ Bool (O.tagFiltration e k) ⊤ run) (i : I) :
    (W.conditioned (ranks b) R)[fun ω => if run ω = true ∧ O.nextSite k ω.1 = i
      then (1:ℝ) else 0 | O.tagFiltration e k] =ᵐ[W.conditioned (ranks b) R]
      fun ω => if run ω = true ∧ i ∈ O.rem k ω.1 then 1 / (O.rem k ω.1).card else 0 := by
  haveI := W.conditioned_prob (ranks b) hp
  have hm := (O.tagFiltration e).le k
  have hf : Fresh (W.conditioned (ranks b) R) (O.tagFiltration e k) (draw (O.index k)) := by
    refine fresh_coordinate W ((O.tagFiltration e).le 0 _ hR) hp hm _ ?_
    intro A hA u v
    rw [preimage_inter,hA.2.1 k le_rfl u v,hR.2.1 k (Nat.zero_le _) u v]
  exact hf.pick_uniform hm run _ hr (O.rem_known e k)
    (fun ω _ => (O.card k hk.le ω.1).trans (O.length k hk).symm) i

def installed (g : ℝ) (k : ℕ) (ω : Trial b ι) := g * mark (e (O.nextSite k ω.1)) ω

theorem installed_meas (g : ℝ) (k : ℕ) : Measurable (O.installed e g k) := by
  intro B hB
  have he : O.installed e g k ⁻¹' B = ⋃ i : I, {ω : Trial b ι | O.nextSite k ω.1 = i} ∩
      {ω | g * mark (e i) ω ∈ B} := by
    ext ω
    simp [installed]
  rw [he]
  refine MeasurableSet.iUnion fun i => MeasurableSet.inter
    (measurable_fst (O.next_meas k (t := {i}) trivial)) ?_
  have hm : Measurable (mark (e i) : Trial b ι → ℝ) := by
    unfold mark
    fun_prop
  exact (measurable_const.mul hm) hB

theorem installed_adapted (g : ℝ) (k : ℕ) :
    Measurable[O.tagFiltration e (k+1)] (O.installed e g k) := by
  intro B hB
  refine ⟨O.installed_meas e g k hB,?_,?_⟩
  · intro n hn u v
    ext ω
    have hh := O.next_respects k (transposeRank (O.index n) u v ω.1) ω.1
      (fun l hl => O.swap_earlier (hl.trans_le hn) ω.1 u v)
    change g * mark (e (O.nextSite k (transposeRank (O.index n) u v ω.1))) ω ∈ B ↔ g * mark (e (O.nextSite k ω.1)) ω ∈ B
    rw [hh]
  · intro i z s x hi
    rw [O.succ] at hi
    have he := e.injective.ne (Finset.mem_erase.mp hi).1.symm
    simp [installed,mark,insertStream,replace,he]

theorem untouched (k : ℕ) (hk : k < O.sites.card) (i : I)
    {A : Set (Trial b ι)} (ha : MeasurableSet[O.tagFiltration e k] A) :
    Hidden (e i) (A ∩ {ω | O.nextSite k ω.1 = i}) := by
  refine ⟨((O.tagFiltration e).le k _ ha).inter
    (measurable_fst (O.next_meas k (t := {i}) trivial)),?_⟩
  intro z s x
  by_cases hh : O.nextSite k z.1.1 = i
  · have hi : i ∈ O.rem k z.1.1 := hh ▸ O.mem k hk z.1.1
    exact and_congr (ha.2.2 i z s x hi) Iff.rfl
  · simp [insertStream,hh]

end Anderson.Scheduling.Order
