module

public import General.ConcreteContinuationPrestate
public import General.InverseRows

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The inverse-row part of the read guard on an arbitrary live
port set. Only the finite shell bound and the distant-entry estimate
are used in addition to the prefix bootstrap. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45 AndersonAC.S45.Initial
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

theorem row_identity {s : S45.State I} {t : ℝ} (h : s.ward t) : s.F t *ᵥ s.p = s.q := by
  funext i
  rw [Matrix.mulVec, dotProduct, State.q, ← AgentS45.ward_row h i]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem inverse_rows (d : ℕ) {C H : ℝ} (hC : 1 ≤ C) (hH : 2*C ≤ H)
    (hH' : 10*(2*C)^3 ≤ H) :
    ∃ B > (0:ℝ), ∃ t₀ > 0,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (D : SplitSweep I) (dist : I → I → ℝ),
    D.Physical C → D.t < t₀ → ShellBounds d H (portDist dist) → D.Far dist H →
    ∀ R, D.Stable C R → rowNorm ((D.current R).P D.t) ≤ B * logFactor D.t := by
  have hc : 0 < 2*C := by linarith
  have hβ : 0 < beta := by norm_num [beta,S45.delta]
  obtain ⟨B,hB,c,_,t,ht,hinv⟩ := AgentS45.Prefix.inverse_row_finite d H (1/2) beta
    (by linarith) (by norm_num) (by norm_num) hβ
  obtain ⟨u,hu,hsmall⟩ := poly_small_power beta ((1/2)/(2*C)) hβ (by positivity)
  refine ⟨B,hB,min t u,lt_min ht hu,?_⟩
  intro I _ _ D dist h ht' hshell hfar R hs
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht'
  have hp := hs.1.scale.1
  have hu' := (le_div_iff₀' hc).mp (hsmall D.t hp ht₂).le
  have hd := broad_prestate_bounds _ _ _ hs.1 (by linarith) hu'
  have hsymm : (D.current R).g.IsSymm := h.symm R
  exact (hinv _ D.t (D.current R) _ hp ht₁ (poly_shell_subtype hshell (ports R))
    hs.2 hsymm (fun i => ⟨(one_div_le_one_div_of_le hc hH).trans (hs.1.broad i).2.1,
      (hs.1.broad i).2.2.trans hH⟩) (row_identity hs.1.ward)
    (fun i => (hd i).2.1.trans
      (mul_le_mul_of_nonneg_right hH' (Real.rpow_nonneg hp.le _))) (hfar R)).2.1

end Anderson.Sweep.SplitSweep
