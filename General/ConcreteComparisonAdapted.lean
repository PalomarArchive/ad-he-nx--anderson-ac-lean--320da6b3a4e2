module

public import General.ConcreteComparisonCanonical
public import General.FirstState

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The terminal preliminary history contains the marks of every tile,
including the rejected ones, and none of the conditional stream reveals.
The physical reset is adapted to this history. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep Split MeasureTheory Set OAI.Anderson

variable {d m : ℕ} {g C t K : ℝ} (T : ∀ a : Block d m g, PreScore a C)

abbrev preliminary (d m : ℕ) (g : ℝ) :=
  blocks d m g (Fintype.card (Block d m g))

theorem live_known (hm : startDepth g ≤ m) (i : Torus d m) :
    MeasurableSet[preliminary d m g] {ω | i ∈ (firstState T ω).live} := by
  have hn : number (home g i) < Fintype.card (Block d m g) := (Fintype.equivFin _ _).isLt
  have h₁ : MeasurableSet[preliminary d m g] (T (home g i)).rejected :=
    (blocks d m g).mono hn _ (T (home g i)).rejected_known
  have h₂ : MeasurableSet[preliminary d m g] {ω : Sample d m | ω.2 i ∈ tagged (rarity d)} := by
    refine ⟨(tagged_meas _).preimage ((measurable_pi_apply i).comp measurable_snd), ?_⟩
    intro x y he
    simp only [Set.mem_ofPred, tagged, Set.mem_preimage, (he.2 i hn).1]
  have he : {ω | i ∈ (firstState T ω).live} =
      (T (home g i)).rejected ∪ {ω : Sample d m | ω.2 i ∈ tagged (rarity d)}ᶜ := by
    ext ω
    exact remains T ω hm i
  rw [he]
  exact h₁.union h₂.compl

theorem mark_known (i : Torus d m) : Measurable[preliminary d m g] (mark i) := by
  have hn : number (home g i) < Fintype.card (Block d m g) := (Fintype.equivFin _ _).isLt
  have hh : Measurable (fun ω : Sample d m => mark i ω) := by unfold mark; fun_prop
  intro U hU
  refine ⟨hh hU, ?_⟩
  intro x y he
  simp only [Set.mem_preimage, mark, (he.2 i hn).2]

theorem values_known (hm : startDepth g ≤ m) :
    Measurable[preliminary d m g] fun ω => (firstState T ω).V := by
  let : MeasurableSpace (Sample d m) := preliminary d m g
  refine Measurable.of_eval fun i => ?_
  exact Measurable.ite (live_known T hm i) measurable_const ((mark_known i).const_mul g)

theorem canonical_known (E : ℝ) (hm : startDepth g ≤ m) (ht : 0 < t) (hK : 0 < K) :
    Measurable[preliminary d m g] fun ω => canonical E t K (firstState T ω) := by
  let : MeasurableSpace (Sample d m) := preliminary d m g
  exact measurable_canonical E ht hK (firstState T) (live_known T hm) (values_known T hm)

end Anderson.Scheduling.Recenter
