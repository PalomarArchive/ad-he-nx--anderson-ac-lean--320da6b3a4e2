module

public import General.ConcreteContinuationOutgoing
public import General.ConcreteContinuationInverse

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The inverse energy at a completed split sweep is multiplicatively
close to the affine target, with constant two, independently of the size
of the state and the history of earlier successful sweeps. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

def target (y : I → ℝ) :=
  D.θ * (D.base Finset.univ).X D.t y + (1-D.θ) * (∑ i, y i ^ 2 / (D.r i).im ^ 2)

def Affine : Prop :=
  ∀ y, neutral y →
    (1-2*power D.t (S45.delta / 10)) * D.target y ≤ D.outgoing.X (D.θ * D.t) y ∧
    D.outgoing.X (D.θ * D.t) y ≤ (1+2*power D.t (S45.delta / 10)) * D.target y

theorem on_reserves (y : I → ℝ) :
    (fun x => if hx : x ∈ ports (∅ : Finset I) then
      (y ∘ D.reserveEquiv.symm) ⟨x,hx⟩ else 0) = reserveCharge y := by
  funext x
  rcases x with ⟨i,b⟩
  cases b <;> simp [mem_ports,reserveCharge,reserveEquiv]

private theorem affine_bound {x X ε : ℝ} (hε : 0 ≤ ε ∧ ε ≤ 1/2) (hp : 0 ≤ X)
    (hl : X / (1 + ε) ≤ x) (hu : x ≤ X / (1 - ε)) :
    (1 - 2*ε)*X ≤ x ∧ x ≤ (1 + 2*ε)*X := by
  obtain ⟨h₁,h₂⟩ := hε
  refine ⟨le_trans ?_ hl,hu.trans ?_⟩
  · rw [le_div_iff₀ (by linarith : 0 < 1+ε),mul_right_comm]
    exact mul_le_of_le_one_left hp (by nlinarith)
  · rw [div_le_iff₀ (by linarith : 0 < 1-ε),mul_right_comm]
    exact le_mul_of_one_le_left hp (by nlinarith)

variable {D} {C : ℝ}

theorem Physical.affine (h : D.Physical C) (h₀ : D.Start)
    (he : constantKernel ((D.base Finset.univ).D D.t))
    (hε : power D.t (S45.delta / 10) ≤ 1/2)
    (hm : Comparison (D.lifted.D D.t) (ports ∅) ((D.current ∅).D D.t)
      (power D.t (S45.delta / 10))) : D.Affine := by
  intro y hy
  have hn : neutral (y ∘ D.reserveEquiv.symm) :=
    (Fintype.sum_equiv D.reserveEquiv.symm _ y (fun _ => rfl)).trans hy
  obtain ⟨hl,hu⟩ := hm.2 _ hn
  erw [D.on_reserves y] at hl hu
  have hp := h.theta_pos.le
  have heq : D.target y = D.θ * D.lifted.X D.t (reserveCharge y) :=
    (h.lifted_target h₀ he y hy).symm
  rw [← h.reserve_X,heq]
  refine affine_bound ⟨Real.rpow_nonneg h.ht.le _,hε⟩
    (mul_nonneg hp (AgentS45.dualForm_qform_nonneg _ _)) ?_ ?_
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hl hp
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hu hp

theorem completed {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ > 0, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (D : SplitSweep I),
    D.Physical C → D.t < t₀ → D.Start → constantKernel ((D.base Finset.univ).D D.t) →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N → kept σ N = ∅ →
    (∀ k ≤ N, D.Budget σ k) → D.FormBudget σ N →
    D.Stable C ∅ ∧ D.Affine ∧ constantKernel (D.outgoing.D (D.θ * D.t)) := by
  obtain ⟨t,ht,hcmp⟩ := prefix_comparison hC
  obtain ⟨u,hu,hpow⟩ := Data.power_caps
  refine ⟨min t u,lt_min ht hu,?_⟩
  intro I _ _ _ D h hs h₀ he σ N hf hd hb hL
  obtain ⟨ht',hu'⟩ := lt_min_iff.mp hs
  obtain ⟨hs',hm⟩ := hcmp I D h ht' h₀ he σ N hf hb hL
  rw [hd] at hs' hm
  have hε := (hpow D.t h.ht hu').2.1
  exact ⟨hs',h.affine h₀ he (hε.trans (by norm_num)) hm,h.outgoing_constant hm.1⟩

theorem completed_rows (d : ℕ) {C H : ℝ} (hC : 1 ≤ C) (hH : 2*C ≤ H)
    (hH' : 10*(2*C)^3 ≤ H) :
    ∃ B > (0:ℝ), ∃ t₀ > 0,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (D : SplitSweep I) (dist : I → I → ℝ),
    D.Physical C → D.t < t₀ → ShellBounds d H (portDist dist) → D.Far dist H →
    D.Stable C ∅ → rowNorm (D.outgoing.P (D.θ * D.t)) ≤ B * logFactor (D.θ * D.t) := by
  obtain ⟨B,hB,t,ht,hinv⟩ := inverse_rows d hC hH hH'
  refine ⟨B,hB,t,ht,?_⟩
  intro I _ _ D dist h hs hshell hfar hst
  have ht' := mul_pos h.theta_pos h.ht
  have hu : D.θ * D.t ≤ D.t := mul_le_of_le_one_left h.ht.le (by linarith [h.range.2])
  have hl := Real.log_le_log (one_div_pos.mpr h.ht) (one_div_le_one_div_of_le ht' hu)
  exact (h.outgoing_rowNorm.trans (hinv I D dist h hs hshell hfar ∅ hst)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) hB.le)

end Anderson.Sweep.SplitSweep
