module

public import General.ChargeSolver

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A closed test for the energy and kernel together. Testing every
neutral charge against every vector gives strict positivity away from
constants, without the need to select a measurable pseudoinverse. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory S45 Matrix Set
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

def energyTests (Q : Form I) (A : RMat I) : Prop :=
  A.IsSymm ∧ (∀ f, 0 ≤ qform A f) ∧ (∀ c : ℝ, qform A (fun _ => c) = 0) ∧
  ∀ y, neutral y → ∀ f, 2 * dotProduct y f - qform A f ≤ Q y

theorem energyTests.to_kernel {Q : Form I} {A : RMat I} (h : energyTests Q A) :
    constantKernel A := by
  refine ⟨h.1,h.2.1,fun f => ⟨fun hf => ?_,?_⟩⟩
  · have hzero (y : I → ℝ) (hy : neutral y) : dotProduct y f = 0 := by
      by_contra hn
      let a := (Q y+1)/(2 * dotProduct y f)
      have he := h.2.2.2 y hy (a • f)
      rw [qform_scale,hf,mul_zero,sub_zero,dotProduct_smul,smul_eq_mul] at he
      have hh : 2 * (a * dotProduct y f) = Q y+1 := by
        dsimp [a]
        field_simp
      linarith
    cases isEmpty_or_nonempty I with
    | inl hh => exact ⟨0,fun i => isEmptyElim i⟩
    | inr hh =>
      obtain ⟨i⟩ := hh
      refine ⟨f i,fun j => ?_⟩
      have he := hzero (Pi.single j 1 - Pi.single i 1) (by
        simp [S45.neutral,Finset.sum_sub_distrib,Pi.single_apply])
      simpa [sub_dotProduct,sub_eq_zero] using he
  · rintro ⟨a,ha⟩
    rw [show f = (fun _ => a) from funext ha]
    exact h.2.2.1 a

theorem energyTests_iff (Q : Form I) (A : RMat I) :
    energyTests Q A ↔ constantKernel A ∧ ∀ y, neutral y → dualForm (qform A) y ≤ Q y := by
  constructor
  · intro h
    refine ⟨h.to_kernel,fun y hy => ?_⟩
    apply csSup_le
    · exact ⟨_,(0 : I → ℝ),rfl⟩
    · rintro a ⟨f,rfl⟩
      exact h.2.2.2 y hy f
  · rintro ⟨h,hq⟩
    exact ⟨h.1,h.2.1,fun c => (h.2.2 _).mpr ⟨c,fun _ => rfl⟩,
      fun y hy f => (test_le_sup h hy f).trans (hq y hy)⟩

theorem continuous_form (f : I → ℝ) : Continuous fun A : RMat I => qform A f := by
  simp only [qform,Matrix.mulVec,dotProduct]
  fun_prop

theorem energy_closed (Q : Form I) : IsClosed {A : RMat I | energyTests Q A} := by
  simp only [energyTests,Matrix.IsSymm,setOf_and,setOf_forall]
  refine (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
    ((isClosed_iInter fun f => isClosed_le continuous_const (continuous_form f)).inter
    ((isClosed_iInter fun c => isClosed_eq (continuous_form _) continuous_const).inter ?_))
  exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun f =>
    isClosed_le (continuous_const.sub (continuous_form f)) continuous_const

theorem form_upper_closed (C : ℝ) (Q : Form I) :
    IsClosed {A : RMat I | ∀ x, qform A x ≤ C * Q x} := by
  simp only [setOf_forall]
  exact isClosed_iInter fun x => isClosed_le (continuous_form x) continuous_const

end AndersonAC.Monitor
