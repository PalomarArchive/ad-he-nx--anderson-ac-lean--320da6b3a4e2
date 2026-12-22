module

public import AndersonAC.S78Moment.Moments
public import AndersonAC.S45.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Uniform shell estimates in the nearest-neighbour metric on the
entire torus. The moment comparison follows Yao Xu, AgentS78/
Construction/ResetRowShell under Apache 2.0. -/
noncomputable section
namespace Anderson.Scheduling
open AndersonAC AndersonAC.S78

theorem physical_shell (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ m : ℕ, S45.ShellBounds d H (physicalDistance d m) := by
  obtain ⟨C₀,_,h₀⟩ := SolS78.lattice_exponential_moments_proof d 0 1 (by norm_num)
  obtain ⟨C₂,_,h₂⟩ := SolS78.lattice_exponential_moments_proof d 2 1 (by norm_num)
  refine ⟨max 1 (max C₀ C₂),le_max_left _ _,?_⟩
  intro H hH m
  have ha := (le_max_right (1:ℝ) (max C₀ C₂)).trans hH
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y
    unfold physicalDistance
    positivity
  · intro x y
    unfold physicalDistance
    rw [SimpleGraph.dist_comm]
  · intro x y z
    unfold physicalDistance
    exact_mod_cast (SolS78.nnGraph_connected_proof (d := d) (m := m)).dist_triangle
      (u := x) (v := y) (w := z)
  · intro i
    simp [physicalDistance]
  · intro u hu hu' x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ha)
      (Real.rpow_nonneg hu.le _))
    simpa [S45.power,mul_comm,mul_left_comm,mul_assoc] using h₀ m u hu hu' x
  · intro u hu hu' x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ha)
      (Real.rpow_nonneg hu.le _))
    simpa [S45.power,mul_comm,mul_left_comm,mul_assoc] using h₂ m u hu hu' x

end Anderson.Scheduling
