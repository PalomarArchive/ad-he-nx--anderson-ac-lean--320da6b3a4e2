module

public import General.UniformChoice

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A concrete choice among remaining sites. On active slots a supplied
rank is transported by an equivalence with the remaining finite set. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Set

variable {Ω I : Type} [mΩ : MeasurableSpace Ω] [DecidableEq I] [Nonempty I]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} {N : ℕ}

def pick (R : Finset I) (u : Fin N) : I :=
  if h : R.card = N then
    ((Fintype.equivFinOfCardEq (α := R) (by simpa using h)).symm u).1
  else Classical.arbitrary I

theorem pick_mem {R : Finset I} (h : R.card = N) (u : Fin N) : pick R u ∈ R := by
  rw [pick,dif_pos h]
  exact Subtype.property _

theorem pick_injective {R : Finset I} (h : R.card = N) :
    Function.Injective (pick (N := N) R) := by
  intro u v he
  rw [pick,pick,dif_pos h,dif_pos h] at he
  exact (Fintype.equivFinOfCardEq (α := R) (n := N) (by simpa using h)).symm.injective
    (Subtype.ext he)

theorem pick_image {R : Finset I} (h : R.card = N) :
    R = Finset.univ.image (pick (N := N) R) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    exact pick_mem h u
  · rw [Finset.card_image_of_injective _ (pick_injective h),Finset.card_univ,Fintype.card_fin,h]

theorem Fresh.pick_uniform {d : Ω → Fin N} (h : Fresh (mΩ := mΩ) μ m d) (hm : m ≤ mΩ)
    (run : Ω → Bool) (R : Ω → Finset I)
    (hr : @Measurable _ Bool m ⊤ run) (hR : @Measurable _ (Finset I) m ⊤ R)
    (hsize : ∀ ω, run ω = true → (R ω).card = N) (i : I) :
    μ[fun ω => if run ω = true ∧ pick (R ω) (d ω) = i then (1:ℝ) else 0 | m] =ᵐ[μ]
      fun ω => if run ω = true ∧ i ∈ R ω then 1 / (R ω).card else 0 := by
  letI : MeasurableSpace Ω := mΩ
  refine h.uniform hm run R (fun ω => pick (R ω)) (fun ω => pick (R ω) (d ω)) ?_
    (fun _ _ => rfl) (fun ω hω => pick_injective (hsize ω hω))
    (fun ω hω => pick_image (hsize ω hω)) i
  intro u j
  exact (hr (t := {true}) trivial).inter
    (hR (t := {s : Finset I | pick s u = j}) trivial)

end Anderson.Scheduling
