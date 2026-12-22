module

public import General.ConcreteComparisonSelection
public import General.ConcreteComparisonEntry
public import General.ConcreteComparisonSeed
public import General.ConcreteContinuationOrdinary

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Canonical, measurable representatives of the data used on entry to
the next ordinary sweep. Outside the existence domain the value is zero. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep Matrix AndersonAC AndersonAC.S45 MeasureTheory Set OAI.Anderson

variable {I : Type} [Fintype I] [DecidableEq I]
variable {d m : ℕ} {E t K : ℝ}

theorem measurable_schur (L : Finset I) :
    Measurable fun X : CMat I => SolS78.activeSchur X L := by
  let T (X : CMat I) := X.submatrix (fun i : {i // i ∉ L} => i.val)
    (fun i : {i // i ∉ L} => i.val)
  have he : Measurable fun X : CMat I => (T X)⁻¹ := by
    refine Monitor.measurable_matrix_inv.comp (Measurable.of_eval_matrix T ?_)
    exact fun _ _ => measurable_id.eval_matrix
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [SolS78.activeSchur, Matrix.sub_apply, Matrix.mul_apply]
  refine Measurable.sub measurable_id.eval_matrix (Finset.measurable_sum _ fun k _ => ?_)
  refine Measurable.mul (Finset.measurable_sum _ fun u _ => ?_) measurable_id.eval_matrix
  exact Measurable.mul measurable_id.eval_matrix he.eval_matrix

def selected (E t K : ℝ) (L : Finset (Torus d m)) (V : Torus d m → ℝ) : L → ℂ :=
  reference t K (SolS78.activeSchur (Potential.grid V - (E : ℂ) • 1) L)

def padded (E t K : ℝ) (L : Finset (Torus d m)) (V : Torus d m → ℝ) (i : Torus d m) : ℂ :=
  if hi : i ∈ L then selected E t K L V ⟨i,hi⟩ else 0

def canonical (E t K : ℝ) (s : Potential (Torus d m)) : Torus d m → ℂ :=
  padded E t K s.live s.V

theorem canonical_valid {s : Potential (Torus d m)}
    (ht : 0 < t) (hK : 0 < K) (h : Reentry E t K s) :
    let X := Potential.grid s.V - (E : ℂ) • 1
    let r : s.live → ℂ := fun i => canonical E t K s i.val
    Entry X s.live r t K ∧
    ∀ i, (activeState X s.live r t).fourthRow t Finset.univ i ≤ rowCap t := by
  let X := Potential.grid s.V - (E : ℂ) • 1
  obtain ⟨r, hr⟩ := h
  have hs : Solves (SolS78.activeSchur X s.live) t K r := by
    constructor
    · have hsy : X.IsSymm := (grid_symm _).sub (Matrix.isSymm_one.smul _)
      have hh : X.IsHermitian := (grid_hermitian _).sub (by simp [Matrix.IsHermitian])
      intro i j
      have he := (symm_schur hsy s.live).apply i j
      have hh' := (hermitian_schur hh s.live).apply i j
      rw [he] at hh'
      exact ⟨he.symm, Complex.conj_eq_iff_im.mp hh'⟩
    · intro i
      have hi := hr.1.fixed i
      rw [active_updated] at hi
      exact ⟨(hr.1.broad i).2,hi⟩
  have hr' : (fun i : s.live => canonical E t K s i.val) = r := by
    funext i
    rw [canonical, padded, dite_eq_left i.property, selected]
    exact congrFun (reference_eq ht hK hs) i
  dsimp only
  rw [hr']
  exact hr

theorem measurable_selected (E : ℝ) (L : Finset (Torus d m))
    (ht : 0 < t) (hK : 0 < K) : Measurable (selected E t K L) := by
  refine (measurable_reference ht hK).comp ((measurable_schur L).comp ?_)
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.sub_apply, Potential.grid]
  refine Measurable.sub (Measurable.add measurable_const ?_) measurable_const
  by_cases h : i = j
  · simp only [h, ite_true]
    exact Complex.measurable_ofReal.comp (measurable_pi_apply j)
  · simp only [h, ite_false]
    exact measurable_const

theorem measurable_canonical {Ω : Type*} [MeasurableSpace Ω]
    (E : ℝ) (ht : 0 < t) (hK : 0 < K) (s : Ω → Potential (Torus d m))
    (hl : ∀ i, MeasurableSet {ω | i ∈ (s ω).live})
    (hv : Measurable fun ω => (s ω).V) : Measurable fun ω => canonical E t K (s ω) := by
  have hL (L : Finset (Torus d m)) : MeasurableSet {ω | (s ω).live = L} := by
    simp only [Finset.ext_iff, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    by_cases h : i ∈ L
    · simp only [h, iff_true]
      exact hl i
    · simp only [h, iff_false]
      exact (hl i).compl
  have hr (L : Finset (Torus d m)) : Measurable fun ω => padded E t K L (s ω).V := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ L
    · simp only [padded, dite_eq_left hi]
      exact (measurable_pi_apply ⟨i,hi⟩).comp ((measurable_selected E L ht hK).comp hv)
    · simp only [padded, dite_eq_right hi]
      exact measurable_const
  intro U hU
  have he : (fun ω => canonical E t K (s ω)) ⁻¹' U =
      ⋃ L : Finset (Torus d m), {ω | (s ω).live = L} ∩
        (fun ω => padded E t K L (s ω).V) ⁻¹' U := by
    ext ω
    simp [canonical]
  rw [he]
  exact MeasurableSet.iUnion fun L => (hL L).inter (hr L hU)

end Anderson.Scheduling.Recenter
