module

public import General.ConcreteContinuationEntry
public import AndersonAC.AgentS78.PadNorm

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A stage endpoint in the existing S78 notation supplies the entry
conditions for the two-port recurrence without increasing the K norm. -/
noncomputable section
namespace Anderson.Sweep

open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

theorem activeState_eq {B : CMat I} {s : S78.Endpoint I} {r : I → ℂ} {t : ℝ}
    (hs : S78.IsDampedEndpoint s r t)
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active) :
    (activeState B s.active (fun i => r i.val) t).g = S45.restrict s.g s.active := by
  have he : Matrix.diagonal (fun i : s.active => (t : ℂ)*r i.val) =
      (t : ℂ) • Matrix.diagonal (fun i : s.active => r i.val) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  change (SolS78.activeSchur B s.active -
    Matrix.diagonal (fun i : s.active => (t:ℂ)*r i.val))⁻¹ = _
  rw [← hM,he]
  exact Matrix.inv_eq_right_inv hs.2.2.1

theorem activeState_norm {B : CMat I} {s : S78.Endpoint I} {r : I → ℂ} {t : ℝ}
    (hs : S78.IsDampedEndpoint s r t)
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active) :
    ‖(activeState B s.active (fun i => r i.val) t).K t‖ =
      S78.matrixNorm (S78.squareKernel (S78.normalizedInverse s t)) := by
  let K := S78.squareKernel (S78.normalizedInverse s t)
  have he : (activeState B s.active (fun i => r i.val) t).K t =
      K.submatrix (fun i : s.active => i.val) (fun i : s.active => i.val) := by
    rw [State.K,State.h,activeState_eq hs hM]
    rfl
  rw [he,AgentS78.matrixNorm_eq_l2]
  refine AgentS78.norm_submatrix_of_support _ Subtype.val_injective K ?_
  intro i j h
  have hij : i ∉ s.active ∨ j ∉ s.active := by
    rcases h with hi|hj
    · exact Or.inl (fun h => hi ⟨i,h⟩ rfl)
    · exact Or.inr (fun h => hj ⟨j,h⟩ rfl)
  simp [K,S78.squareKernel,S78.normalizedInverse,hs.2.1 i j hij]

theorem activeState_row {B : CMat I} {s : S78.Endpoint I} {r : I → ℂ} {t : ℝ}
    (hs : S78.IsDampedEndpoint s r t)
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active)
    (i : s.active) :
    (activeState B s.active (fun i => r i.val) t).fourthRow t Finset.univ i ≤
      S78.rowFour (S78.normalizedInverse s t) i.val := by
  rw [State.fourthRow,State.h,activeState_eq hs hM]
  let f := fun j => ‖S78.normalizedInverse s t i.val j‖ ^ 4
  change (∑ j : s.active, f j.val) ≤ ∑ j, f j
  rw [Finset.sum_coe_sort s.active f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => pow_nonneg (norm_nonneg _) _)

open OAI.Anderson

theorem entry_of_stage {d m n₀ j : ℕ} {u cP CP cL CL C₀ C : ℝ}
    {B : CMat (Torus d m)} {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}
    (hs : S78.IsDampedEndpoint s r (S78.stageScale u j m))
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active)
    (hb : S78.StageBounds d m n₀ j u cP CP cL CL C₀ s r)
    (hC : CP ≤ C) (hc : 1/C ≤ cP) :
    let t := S78.stageScale u j m
    let r₀ := fun i : s.active => r i.val
    Fintype.card (Torus d m) ≤ 2 * s.active.card ∧
    Entry B s.active r₀ t C ∧
    ∀ i, (activeState B s.active r₀ t).fourthRow t Finset.univ i ≤ rowCap t := by
  obtain ⟨hdiag,hrow,hk,_,hsize,_,_⟩ := hb
  refine ⟨hsize,⟨?_,?_,(activeState_norm hs hM).le.trans hk⟩,?_⟩
  · intro i
    have hi := hdiag i.val i.property
    exact ⟨hi.2.2.2.trans hC,hc.trans hi.2.1⟩
  · intro i
    rw [activeState_eq hs hM]
    exact (hdiag i.val i.property).1
  · intro i
    exact (activeState_row hs hM i).trans (hrow i.val)

end Anderson.Sweep
