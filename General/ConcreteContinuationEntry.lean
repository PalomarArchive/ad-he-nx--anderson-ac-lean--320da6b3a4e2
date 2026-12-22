module

public import General.ConcreteContinuationRows
public import General.ConcreteContinuationExit
public import General.LastInverse

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Entering a sweep on an adaptive live set. The endpoint data are on
the old Schur block, and the sweep itself is constructed on the new
Schur block. The equality between them is proved by active damping. -/
noncomputable section
namespace Anderson.Sweep

open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

def activeState (B : CMat I) (A : Finset I) (r : A → ℂ) (t : ℝ) : S45.State A :=
  ⟨(SolS78.activeSchur B A - Matrix.diagonal (fun i => (t:ℂ) * r i))⁻¹,r⟩

structure Entry (B : CMat I) (A : Finset I) (r : A → ℂ) (t C : ℝ) : Prop where
  broad : ∀ i, ‖r i‖ ≤ C ∧ 1/C ≤ (r i).im
  fixed : ∀ i, (activeState B A r t).g i i = r i
  contraction : ‖(activeState B A r t).K t‖ ≤ 1/3

def split (B : CMat I) (A : Finset I) (r : A → ℂ) (ξ : I → ℝ) (t θ : ℝ) : SplitSweep A :=
  ⟨SolS78.activeSchur B A,r,fun i => ξ i.val,t,θ⟩

def before (B : CMat I) (A : Finset I) (ξ : I → ℝ) (θ : ℝ) : CMat I :=
  matrix B (fun i => ((Real.sqrt (1-θ) * ξ i : ℝ) : ℂ)) A

variable {B B₀ : CMat I} {A : Finset I} {r : A → ℂ} {ξ : I → ℝ} {t θ C : ℝ}

theorem split_start_matrix (h : B₀ = before B A ξ θ) :
    ((split B A r ξ t θ).base Finset.univ).g = (activeState B₀ A r t).g := by
  change ((split B A r ξ t θ).full Finset.univ)⁻¹ =
    (SolS78.activeSchur B₀ A - Matrix.diagonal (fun i => (t:ℂ) * r i))⁻¹
  rw [h,before,(active_damping B _ A).2,SplitSweep.full_univ]
  rfl

theorem Entry.physical (he : Entry B₀ A r t C)
    (ht : 0 < t) (hθ : 1/4 ≤ θ ∧ θ ≤ 3/4) (hc : 1 ≤ C)
    (hs : B.IsSymm) (hh : B.IsHermitian) (ξ : I → ℝ) :
    (split B A r ξ t θ).Physical C :=
  ⟨ht,hθ,symm_schur hs A,hermitian_schur hh A,hc,he.broad⟩

theorem Entry.start (he : Entry B₀ A r t C) (h : B₀ = before B A ξ θ) :
    (split B A r ξ t θ).Start := by
  refine ⟨fun i => ?_,?_⟩
  · rw [split_start_matrix h]
    exact he.fixed i
  · rw [State.K,State.h,split_start_matrix h]
    exact he.contraction

theorem split_rows (h : B₀ = before B A ξ θ)
    (hr : ∀ i, (activeState B₀ A r t).fourthRow t Finset.univ i ≤ rowCap t) :
    ∀ i, ((split B A r ξ t θ).base Finset.univ).fourthRow t Finset.univ i ≤ rowCap t := by
  intro i
  rw [State.fourthRow,State.h,split_start_matrix h]
  exact hr i

theorem split_exit_matrix {η : ℝ} (hη : θ*t = η) :
    (split B A r ξ t θ).finish =
      SolS78.activeSchur B A - Matrix.diagonal (fun i => (η:ℂ) * r i) := by
  subst η
  rfl

end Anderson.Sweep
