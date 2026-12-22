module

public import General.ConcreteContinuationBootstrap

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The terminal inverse uses exactly θt as damping. The reference
constants and the threshold work for every finite active index set,
every real vector of inputs and every successful pivot order. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45 AndersonAC.S45.Initial
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

def Successful : Prop :=
  ∃ (σ : ℕ → Option I) (N : ℕ),
    FreshOrder σ N ∧ kept σ N = ∅ ∧ ∀ k ≤ N, D.Budget σ k

def finish : CMat I :=
  D.S - Matrix.diagonal (fun i => ((D.θ * D.t : ℝ):ℂ) * D.r i)

theorem full_empty : D.full ∅ = D.finish := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [finish,full,cost,stepValue,scale,mass,offset]
    <;> ring
  · simp [finish,full,Matrix.diagonal_apply,hij]

theorem full_univ : D.full Finset.univ =
    D.S - Matrix.diagonal (fun i => ((Real.sqrt (1-D.θ) * D.ξ i : ℝ) : ℂ)) -
      Matrix.diagonal (fun i => (D.t:ℂ) * D.r i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [full,cost,stepValue,scale,mass,offset]
    <;> ring
  · simp [full,Matrix.diagonal_apply,hij]

theorem keep_true (i : I) : (i,true) ∈ (D.live ∅).live :=
  (mem_ports _ _).mpr (Or.inl rfl)

theorem final_raw (i : I) :
    (D.current ∅).rawLag ⟨(i,true),D.keep_true i⟩ =
      (D.weight true : ℂ)^2 * (D.finish⁻¹ i i - D.r i) := by
  change (D.live ∅).g (i,true) (i,true) - D.ref (i,true) = _
  rw [D.entry (D.keep_true i) (D.keep_true i),D.full_empty]
  simp only [ref]
  ring

theorem final_estimate {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ > 0, ∀ (I : Type) [Fintype I] [DecidableEq I] (D : SplitSweep I),
    D.Physical C → D.t < t₀ → D.Start → D.Successful →
    ∀ i, ‖D.finish⁻¹ i i - D.r i‖ ≤ 20 * (2*C)^3 * power D.t beta ∧
        ‖D.finish⁻¹ i i - D.r i‖ ≤ 1/C - (1/C)/2 := by
  have hc : 1 ≤ 2*C := by linarith
  have hc' : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨u,hu,hpre⟩ := stable_prefix hC
  obtain ⟨v,hv,_,hsmall⟩ := exists_small_scale hc
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro I _ _ D h ht h₀ hs i
  obtain ⟨hu',hv'⟩ := lt_min_iff.mp ht
  obtain ⟨σ,N,hf,he,hb⟩ := hs
  have hp := hpre I D h hu' h₀ σ N hf hb N le_rfl
  rw [he] at hp
  obtain ⟨h₁,h₂⟩ := hsmall D.t h.ht hv'
  have hm := (broad_prestate_bounds _ _ _ hp.1 hc h₁ ⟨(i,true),D.keep_true i⟩).1
  rw [D.final_raw,norm_mul,← Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hm
  have hh := (mul_le_mul_of_nonneg_right (h.weight_bounds true).1 (norm_nonneg _)).trans hm
  have hlag : ‖D.finish⁻¹ i i - D.r i‖ ≤ 20 * (2*C)^3 * power D.t beta := by linarith
  refine ⟨hlag,hlag.trans ?_⟩
  rw [show (1:ℝ)/C - (1/C)/2 = (1/2)/C by ring,le_div_iff₀ hc']
  linarith

end Anderson.Sweep.SplitSweep
