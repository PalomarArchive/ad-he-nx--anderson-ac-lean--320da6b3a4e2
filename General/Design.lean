module

public import General.Panel
public import General.Instrument

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A tile design specifies the linear extension and the matrix and
scalar measurements. It is fixed before sampling any of the disorder.
The same design is used on every possible surviving set. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45 AndersonAC.Monitor
open scoped Matrix Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} {j : Block d m g}

structure Design (j : Block d m g) (C : ℝ) where
  s : ℕ
  dim : Fin s → ℕ
  kind : Fin s → MonitorKind
  dimensions : (∑ i, (dim i : ℝ)) ≤ C * (width d g : ℝ)
  n : ℕ
  B : Matrix (Torus d m) (Fin n) ℝ
  A : ∀ L : Finset (Torus d m), Form L
  instrument : ∀ i, Instrument (Torus d m) n (dim i) (kind i)

namespace Design
variable (M : Design j C)

def panel : Panel j C where
  s := M.s
  dim := M.dim
  kind := M.kind
  dimensions := M.dimensions
  view := fun i L => (M.instrument i).screen M.B L (M.A L)

def bounds (u : Packet (Torus d m)) : Prop :=
  ∀ i, ‖(M.instrument i).observe M.B u‖ ≤ monitorBudget (initial g m) (M.kind i)

def localData (L : Finset (Torus d m)) (s : S45.State L) : Prop :=
  rowNorm (s.P (initial g m)) ≤ C * logFactor (initial g m) ∧
  (∀ x, qform (s.D (initial g m)) x ≤ C * M.A L x) ∧
  (∀ y, M.A L (M.B.submatrix Subtype.val id *ᵥ y) ≤ C * l2sq y) ∧
  ∀ y, neutral y →
    l2sq ((M.B.submatrix (Subtype.val : L → Torus d m) id)ᵀ *ᵥ y) ≤
      C * pull L (Data.coarse d m (initial g m)) y

theorem tests_of_data (L : Finset (Torus d m)) (s : S45.State L)
    (h : Prestate (initial g m) C (pull L (Data.lattice d m))
      (pull L (Data.coarse d m (initial g m))) s)
    (hl : M.localData L s) : M.panel.tests L s := fun _ => ⟨h,hl⟩

theorem bounds_zero (ht : 0 ≤ initial g m) : M.bounds 0 := by
  intro i
  rw [Instrument.observe_zero,norm_zero]
  cases M.kind i <;> exact Real.rpow_nonneg ht _

end Design
end Anderson.Scheduling
