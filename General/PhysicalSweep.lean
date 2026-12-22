module

public import General.SweepData
public import General.ScaleWindow
public import AndersonAC.S9Fin.Basic

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The common physical input on the torus. All supports and determinant
conditions hold before an adaptive schedule is chosen. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set OAI.Anderson Sweep

variable {α : Type} [MeasurableSpace α] {d m : ℕ} {P : Law} {p : ℝ} (W : Split P p)
variable (Q : Measure α) [IsProbabilityMeasure Q]

theorem physical_symm (d m : ℕ) (g : ℝ) (ω : Experiment α (Torus d m)) :
    (W.physical d m g ω).IsSymm := by
  apply Matrix.IsSymm.ext
  intro x y
  have hplus (j : Fin d) : (x = y + torusBasisVector j) ↔
      (y = x - torusBasisVector j) := by
    constructor <;> intro h <;> simp [h]
  have hminus (j : Fin d) : (x = y - torusBasisVector j) ↔
      (y = x + torusBasisVector j) := by
    constructor <;> intro h <;> simp [h]
  simp only [physical,hplus,hminus]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact add_comm _ _
  · by_cases h : x = y <;> simp [h,eq_comm]

theorem sweep_data {g : ℝ} (hg : 0 < g) (E : ℝ)
    (r : Torus d m → ℂ) {c : ℝ} (hc : 0 < c) (hr : ∀ i, c ≤ (r i).im) :
    ∀ᵐ ω ∂W.random Q (Torus d m), ∃ D : Sweep.Data (Torus d m),
      D.B = W.physical d m g ω - (E:ℂ) • 1 ∧ D.r = r ∧ D.t = initial g m ∧
      D.ξ = (fun i => g * W.sample (ω.2 i)) ∧ D.p = c := by
  filter_upwards [W.exact_matrix Q d m g,W.terminal_inverses Q d m hg E] with ω he hi
  have hh := AndersonAC.SolS9.periodicHamiltonian_isHermitian_proof d m
    (g*P.R) (W.trueConfig d m ω)
  rw [he] at hh
  refine ⟨{
    B := W.physical d m g ω - (E:ℂ) • 1
    r := r
    ξ := fun i => g * W.sample (ω.2 i)
    t := initial g m
    p := c
    ht := by unfold initial height; positivity
    hp := hc
    lower := hr
    hermitian := hh.sub (by simp [Matrix.IsHermitian])
    symmetric := (W.physical_symm d m g ω).sub (Matrix.isSymm_one.smul _)
    terminals := complement_unit hi
  },rfl,rfl,rfl,rfl,rfl⟩

/-- At the beginning every random potential is canceled. -/
theorem first_full {g E : ℝ} (ω : Experiment α (Torus d m))
    (D : Sweep.Data (Torus d m)) (hB : D.B = W.physical d m g ω - (E:ℂ) • 1)
    (hv : D.ξ = fun i => g * W.sample (ω.2 i)) :
    D.full Finset.univ = W.physical d m 0 ω - (E:ℂ) • 1 -
      (D.t:ℂ) • Matrix.diagonal D.r := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Data.full,Sweep.matrix,hB,physical,Data.cost,stepValue,hv]
    <;> ring
  · simp [Data.full,Sweep.matrix,hB,physical,Matrix.diagonal_apply,hij]

end Anderson.Split
