module

public import General.PortHistory

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional selection for a mixed block. Both the unexposed site
stream and the unused sign have their correct law on a firing event. -/
noncomputable section
namespace Anderson.Scheduling.Ports
open MeasureTheory Scales Split Set Seeds

variable {I ι : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable [Fintype ι] [DecidableEq ι] (U : Ports I ι)
variable {P : Law} {p : ℝ} (W : Split P p) {l : ℕ}

theorem conditional_choice {R : Set (Trial capacity ι)} (hR : MeasurableSet[U.history l 0] R)
    (hp : 0 < (W.random (ranks capacity) ι).real R) (k : ℕ) (hk : k < U.order.sites.card)
    (run : Trial capacity ι → Bool) (hr : @Measurable _ Bool (U.history l k) ⊤ run) (i : I) :
    (W.conditioned (ranks capacity) R)[fun ω => if run ω = true ∧ U.order.nextSite k ω.1 = i
      then (1:ℝ) else 0 | U.history l k] =ᵐ[W.conditioned (ranks capacity) R]
      fun ω => if run ω = true ∧ i ∈ U.order.rem k ω.1 then 1 / (U.order.rem k ω.1).card else 0 := by
  haveI := W.conditioned_prob (ranks capacity) hp
  have hm := (U.history l).le k
  have hf : Fresh (W.conditioned (ranks capacity) R) (U.history l k) (draw (U.order.index k)) := by
    refine fresh_coordinate W ((U.history l).le 0 _ hR) hp hm _ ?_
    intro A hA u v
    rw [preimage_inter,hA.2.1 k le_rfl u v,hR.2.1 k (Nat.zero_le _) u v]
  exact hf.pick_uniform hm run _ hr (U.rem_known l k)
    (fun ω _ => (U.order.card k hk.le ω.1).trans (U.order.length k hk).symm) i

theorem unused (k : ℕ) (hk : k < U.order.sites.card) (i : I)
    {A : Set (Trial capacity ι)} (ha : MeasurableSet[U.history l k] A) :
    let S := A ∩ {ω | U.order.nextSite k ω.1 = i}
    MeasurableSet S ∧ (U.physical i = true → Before (U.site i) l S) ∧ flip (U.aux i) ⁻¹' S = S := by
  have hm := ((U.history l).le k _ ha).inter
    (measurable_fst (U.order.next_meas k (t := {i}) trivial))
  refine ⟨hm,fun hreal => ⟨hm,?_⟩,?_⟩
  · intro z
    by_cases h : U.order.nextSite k z.1.1.1 = i
    · have hmem : i ∈ U.order.rem k z.1.1.1 := h ▸ U.order.mem k hk z.1.1.1
      simpa only [mem_inter_iff,mem_setOf_eq,insertStream,h,and_true] using ha.2.2.1 i z hmem hreal
    · simp [insertStream,h]
  · ext ω
    simp only [mem_preimage,mem_inter_iff,mem_setOf_eq,U.next_flip]
    by_cases h : U.order.nextSite k ω.1 = i
    · have hmem : i ∈ U.order.rem k ω.1 := h ▸ U.order.mem k hk ω.1
      exact and_congr (ha.2.2.2 i ω hmem) Iff.rfl
    · simp [h]

end Anderson.Scheduling.Ports
