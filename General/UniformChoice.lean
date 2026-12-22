module

public import AndersonAC.MathImports

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Modified to import only the Mathlib modules needed here.

/-! Drawing a fresh rank from a fixed finite set is enough to order
a predictable, changing collection of remaining slots. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Set

variable {Ω U I : Type} [mΩ : MeasurableSpace Ω] [DecidableEq U] [Fintype U]
variable [DecidableEq I] {μ : Measure Ω} [IsProbabilityMeasure μ]

def flag (d : Ω → U) (u : U) (ω : Ω) : ℝ := if d ω = u then 1 else 0

def Fresh (μ : Measure Ω) (m : MeasurableSpace Ω) (d : Ω → U) : Prop :=
  (∀ u, MeasurableSet[mΩ] {ω | d ω = u}) ∧
  ∀ u, μ[flag d u | m] =ᵐ[μ] fun _ => 1 / (Fintype.card U : ℝ)

theorem flag_int {d : Ω → U} (h : ∀ u, MeasurableSet[mΩ] {ω | d ω = u}) (u : U) :
    Integrable (flag d u) μ := by
  have he : flag d u = {ω | d ω = u}.indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp [flag,indicator]
  rw [he]
  exact (integrable_const _).indicator (h u)

theorem Fresh.uniform {d : Ω → U} {m : MeasurableSpace Ω} (h : Fresh (mΩ := mΩ) μ m d) (hm : m ≤ mΩ)

    (run : Ω → Bool) (R : Ω → Finset I) (lookup : Ω → U → I) (slot : Ω → I)
    (known : ∀ u i, MeasurableSet[m] {ω | run ω = true ∧ lookup ω u = i})
    (chosen : ∀ ω, run ω = true → slot ω = lookup ω (d ω))
    (inj : ∀ ω, run ω = true → Function.Injective (lookup ω))
    (enum : ∀ ω, run ω = true → R ω = Finset.univ.image (lookup ω)) (i : I) :
    μ[fun ω => if run ω = true ∧ slot ω = i then (1:ℝ) else 0 | m] =ᵐ[μ]
      fun ω => if run ω = true ∧ i ∈ R ω then 1 / (R ω).card else 0 := by
  letI : MeasurableSpace Ω := mΩ
  let E (u : U) := {ω | run ω = true ∧ lookup ω u = i}
  let f (u : U) := (E u).indicator (flag d u)
  have he : (fun ω => if run ω = true ∧ slot ω = i then (1:ℝ) else 0) = ∑ u, f u := by
    funext ω
    rw [Finset.sum_apply,Finset.sum_eq_single (d ω)]
    · by_cases hr : run ω = true
      · simp [f,E,indicator,hr,chosen ω hr,flag]
      · simp [f,E,indicator,hr]
    · intro u _ hu
      simp [f,E,indicator,flag,Ne.symm hu]
    · simp
  have hi (u : U) : Integrable (f u) μ := (flag_int (mΩ := mΩ) (μ := μ) h.1 u).indicator (hm _ (known u i))
  have hs (u : U) : μ[f u | m] =ᵐ[μ] (E u).indicator (fun _ => 1 / (Fintype.card U : ℝ)) := by
    filter_upwards [condExp_indicator (flag_int (mΩ := mΩ) (μ := μ) h.1 u) (known u i),h.2 u] with ω hω hω'
    refine hω.trans ?_
    by_cases hw : ω ∈ E u
    · exact (indicator_of_mem hw _).trans (hω'.trans (indicator_of_mem hw (fun _ => 1 / (Fintype.card U : ℝ))).symm)
    · exact (indicator_of_notMem hw _).trans (indicator_of_notMem hw _).symm
  rw [he]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (f := f) (fun u _ => hi u) m,
    ae_all_iff.mpr hs] with ω hω hω'
  rw [hω,Finset.sum_apply]
  simp_rw [hω']
  by_cases hr : run ω = true
  · have hc : (R ω).card = Fintype.card U := by
      rw [enum ω hr,Finset.card_image_of_injective _ (inj ω hr),Finset.card_univ]
    rw [hc]
    by_cases hmem : i ∈ R ω
    · rw [if_pos ⟨hr,hmem⟩]
      rw [enum ω hr] at hmem
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hmem
      rw [Finset.sum_eq_single u]
      · exact indicator_of_mem (show ω ∈ E u from ⟨hr,hu⟩) _
      · intro w _ hw
        exact indicator_of_notMem (show ω ∉ E w from fun he =>
          hw (inj ω hr (he.2.trans hu.symm))) _
      · simp
    · rw [if_neg (fun h => hmem h.2)]
      exact Finset.sum_eq_zero fun u _ => indicator_of_notMem
        (show ω ∉ E u from fun he => hmem (by
          rw [enum ω hr]
          exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,he.2⟩)) _
  · rw [if_neg (fun h => hr h.1)]
    exact Finset.sum_eq_zero fun u _ => indicator_of_notMem
      (show ω ∉ E u from fun he => hr he.1) _

end Anderson.Scheduling
