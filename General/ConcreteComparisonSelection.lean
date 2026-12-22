module

public import General.ConcreteComparisonPoint
public import General.IncrementMeas
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The selected reference depends measurably only on the current active
Schur block. The domain of existence is Borel by the Lusin–Souslin
theorem applied to the injective projection of the solution graph.
-/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep Matrix AndersonAC AndersonAC.S45 MeasureTheory Set

variable {I : Type} [Fintype I] [DecidableEq I]
variable {M : CMat I} {r : I → ℂ} {t K : ℝ}

open scoped Classical in
def reference (t K : ℝ) (M : CMat I) : I → ℂ :=
  if h : ∃ r, Solves M t K r then h.choose else 0

theorem reference_eq (ht : 0 < t) (hK : 0 < K) (h : Solves M t K r) :
    reference t K M = r := by
  have he : ∃ u, Solves M t K u := ⟨r,h⟩
  rw [reference, dite_eq_left he]
  exact Solves.unique ht hK he.choose_spec h

private def solutionGraph (t K : ℝ) : Set (CMat I × (I → ℂ)) :=
  {p | Solves p.1 t K p.2}

private theorem graph_measurable (t K : ℝ) :
    MeasurableSet (solutionGraph (I := I) t K) := by
  have hg : Measurable fun p : CMat I × (I → ℂ) => S78.resetInverse p.1 p.2 t := by
    refine Monitor.measurable_matrix_inv.comp ?_
    refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [Matrix.sub_apply]
    refine Measurable.sub measurable_fst.eval_matrix ?_
    by_cases h : i = j
    · simp only [h, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      exact ((measurable_pi_apply j).comp measurable_snd).const_mul _
    · simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ h, smul_zero]
      exact measurable_const
  simp only [solutionGraph, Solves, Set.ofPred_forall, Set.ofPred_and]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.inter ?_ ?_) (MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_)
  · exact measurableSet_eq_fun measurable_fst.eval_matrix measurable_fst.eval_matrix
  · exact measurableSet_eq_fun (Complex.measurable_im.comp measurable_fst.eval_matrix) measurable_const
  · exact measurableSet_le measurable_const
      (Complex.measurable_im.comp ((measurable_pi_apply i).comp measurable_snd))
  · exact measurableSet_eq_fun hg.eval_matrix ((measurable_pi_apply i).comp measurable_snd)

theorem measurable_reference (ht : 0 < t) (hK : 0 < K) :
    Measurable (reference (I := I) t K) := by
  let G := solutionGraph (I := I) t K
  have hG : MeasurableSet G := graph_measurable t K
  have hinj : InjOn Prod.fst G := by
    rintro ⟨M,r⟩ hr ⟨N,s⟩ hs (h : M = N)
    subst N
    exact Prod.ext rfl (Solves.unique ht hK hr hs)
  intro U hU
  let : MeasurableSpace.CountablySeparated (CMat I) :=
    inferInstanceAs (MeasurableSpace.CountablySeparated (I → I → ℂ))
  let : StandardBorelSpace (CMat I) := inferInstanceAs (StandardBorelSpace (I → I → ℂ))
  have him : MeasurableSet (Prod.fst '' G) :=
    hG.image_of_measurable_injOn measurable_fst hinj
  have him' : MeasurableSet (Prod.fst '' (G ∩ Prod.snd ⁻¹' U)) :=
    (hG.inter (hU.preimage measurable_snd)).image_of_measurable_injOn measurable_fst
      (hinj.mono inter_subset_left)
  have he : reference t K ⁻¹' U = Prod.fst '' (G ∩ Prod.snd ⁻¹' U) ∪
      ((Prod.fst '' G)ᶜ ∩ (fun _ : CMat I => (0 : I → ℂ)) ⁻¹' U) := by
    ext M
    have hg : M ∈ Prod.fst '' G ↔ ∃ r, Solves M t K r := by
      simp only [G, solutionGraph, Set.mem_image, Set.mem_ofPred, Prod.exists]
      exact ⟨by rintro ⟨N,r,hr,rfl⟩; exact ⟨r, hr⟩, by rintro ⟨r, hr⟩; exact ⟨M,r,hr,rfl⟩⟩
    constructor
    · intro h
      by_cases hs : ∃ r, Solves M t K r
      · obtain ⟨r,hr⟩ := hs
        exact Or.inl ⟨(M,r),⟨hr, (reference_eq ht hK hr) ▸ (show reference t K M ∈ U from h)⟩,rfl⟩
      · right
        refine ⟨mt hg.mp hs, ?_⟩
        simpa only [Set.mem_preimage, reference, dite_eq_right hs] using h
    · rintro (⟨⟨N,r⟩,⟨hr,hu⟩,rfl⟩ | ⟨hs,hu⟩)
      · change reference t K N ∈ U
        rw [reference_eq ht hK (show Solves N t K r from hr)]
        exact hu
      · change reference t K M ∈ U
        rw [reference, dite_eq_right (mt hg.mpr hs)]
        exact hu
  rw [he]
  exact him'.union (him.compl.inter (hU.preimage measurable_const))

end Anderson.Scheduling.Recenter
