module

public import General.ConcreteDecayPhase
public import General.ConcreteContinuationStage
public import General.ConcreteTraceChange

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Physical decay at any positioned endpoint in the assembly. -/
noncomputable section
namespace Anderson.Sweep
open AndersonAC S78 AgentS78Geo Scheduling
variable {d m : ℕ} {E t c C cP P : ℝ} {r : Torus d m → ℂ}
  {p : Potential (Torus d m)} {s : Endpoint (Torus d m)}

theorem Positioned.resolvent_decay (h : Positioned p E t s r)
    (hm : 0 < m) (hmetric : SplitSweep.MetricBound s.active t)
    (hcP : 0 < cP) (hr : ∀ i, cP ≤ (r i).im) (hC : 4/(3*cP) ≤ C)
    (hc : 0 < c) (hcr : c ≤ SolS6.localizationRate d cP / 4)
    (ht : 0 < t) (ht1 : t ≤ 1) (i j : Torus d m) :
    ‖normalizedInverse s t i j‖ ≤ C / Real.sqrt t *
      Real.exp (-c * t * max (physicalDistance d m i j / 2 - t ^ (-1.03 : ℝ)) 0) := by
  have hc' : 0 < C := lt_of_lt_of_le (by positivity) hC
  by_cases ha : i ∈ s.active ∧ j ∈ s.active
  · have hsym : (shiftedGrid p E).IsSymm :=
      (grid_symm p.V).sub (Matrix.isSymm_one.smul (E:ℂ))
    have hherm : (shiftedGrid p E).IsHermitian :=
      (grid_hermitian p.V).sub (by simp [Matrix.IsHermitian])
    let i' : s.active := ⟨i,ha.1⟩
    let j' : s.active := ⟨j,ha.2⟩
    have hg := CT.active_decay s.active _ (symm_schur hsym s.active)
      (hermitian_schur hherm s.active)
      (CT.schur_hops _ (grid_hop p E) _ _ (fun y hy => Finset.mem_compl.mpr hy))
      (fun a => r a.val) (fun _ => 0) hm ht ht1 hcP (fun a => hr a.val) i' j'
    have hval : stepValue (fun i : s.active => r i.val) (fun _ => 0) t =
        (fun i => (t:ℂ) * r i.val) := by funext k; simp [stepValue]
    rw [hval] at hg
    change ‖(Real.sqrt t:ℂ) * (S45.restrict s.g s.active) i' j'‖ ≤ _
    rw [← activeState_eq h.damped h.matrix]
    refine le_trans hg (mul_le_mul (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg t))
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
    have hdist : max (physicalDistance d m i j / 2 - t ^ (-1.03:ℝ)) 0 ≤
        terminalDistance (nnGraph d m) s.activeᶜ i' j' := by
      rw [Finset.compl_eq_univ_sdiff]
      exact max_le (hmetric i j) (terminalDistance_nonneg _ _ _ _)
    rw [neg_mul,neg_mul,neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : c ≤ SolS6.localizationRate d cP)
      ht.le) hdist (le_max_right _ _) (by have : 0 < SolS6.localizationRate d cP := by linarith
                                          positivity)
  · simp only [normalizedInverse,Matrix.smul_apply,h.damped.2.1 i j (not_and_or.mp ha),
      smul_zero,norm_zero]
    positivity

end Anderson.Sweep
