module

public import General.ConcreteContinuationReserve
public import General.TerminalState

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The split sweep also installs an ordinary update of the actual
potential. These estimates allow both accepted ordinary values and the
replacement values used on pending sites. No restriction is placed on
those inputs except through the numerical records of the sweep. -/
noncomputable section
namespace Anderson.Sweep

open Scales OAI.Anderson AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator Matrix

variable {d m j : ℕ} {g E C : ℝ} {s : Potential (Torus d m)} {ξ : Torus d m → ℝ}

def fraction (g : ℝ) (j m : ℕ) := ratio (residual g (j-startDepth g)) (height g m)

theorem fraction_bounds (hg : 0 < g) (hj : startDepth g ≤ j) (hm : j ≤ m) :
    1/4 ≤ fraction g j m ∧ fraction g j m ≤ 5/8 := by
  refine ratio_bounds (residual_pos hg _) (by unfold height; positivity) ?_
  rw [height_eq (hj.trans hm)]
  exact residual_antitone g (Nat.sub_le_sub_right hm _)

theorem fraction_scale (hg : 0 < g) (hj : startDepth g ≤ j) (m : ℕ) :
    fraction g j m * level g j m = level g (j+1) m := by
  have ht := level_pos hg j m
  unfold fraction level ratio
  rw [show j+1-startDepth g = (j-startDepth g)+1 by omega,residual_succ]
  exact div_mul_cancel₀ _ ht.ne'

theorem advance_before (s : Potential (Torus d m)) (g E : ℝ) (j : ℕ) (ξ : Torus d m → ℝ) :
    Potential.grid s.V - (E:ℂ) • 1 =
      before (Potential.grid (s.advance g j m ξ).V - (E:ℂ) • 1)
        s.live ξ (fraction g j m) := by
  ext i k
  by_cases hik : i = k
  · subst k
    by_cases hi : i ∈ s.live <;>
      simp [before,matrix,Potential.grid,Potential.advance,hi,Realization.weight,fraction]
      <;> ring
  · simp [before,matrix,Potential.grid,hik]

theorem grid_symm (V : Torus d m → ℝ) : (Potential.grid V).IsSymm := by
  apply Matrix.IsSymm.ext
  intro x y
  have hplus (j : Fin d) : (x = y + torusBasisVector j) ↔
      (y = x - torusBasisVector j) := by
    constructor <;> intro h <;> simp [h]
  have hminus (j : Fin d) : (x = y - torusBasisVector j) ↔
      (y = x + torusBasisVector j) := by
    constructor <;> intro h <;> simp [h]
  simp only [Potential.grid,hplus,hminus]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact add_comm _ _
  · by_cases h : x = y <;> simp [h,eq_comm]

theorem grid_hermitian (V : Torus d m → ℝ) : (Potential.grid V).IsHermitian := by
  apply Matrix.ext
  intro x y
  rw [Matrix.conjTranspose_apply,(grid_symm V).apply x y]
  by_cases h : x = y <;> simp [Potential.grid,h]

def ordinary (s : Potential (Torus d m)) (g E : ℝ) (j : ℕ)
    (r : s.live → ℂ) (ξ : Torus d m → ℝ) : SplitSweep s.live :=
  split (Potential.grid (s.advance g j m ξ).V - (E:ℂ) • 1) s.live r ξ
    (level g j m) (fraction g j m)

theorem physical_ordinary {r : s.live → ℂ} (hg : 0 < g) (hj : startDepth g ≤ j)
    (hm : j ≤ m) (hc : 1 ≤ C)
    (he : Entry (Potential.grid s.V - (E:ℂ) • 1) s.live r (level g j m) C) :
    (ordinary s g E j r ξ).Physical C ∧ (ordinary s g E j r ξ).Start := by
  obtain ⟨hl,hu⟩ := fraction_bounds hg hj hm
  let V := (s.advance g j m ξ).V
  have hs := (grid_symm V).sub (Matrix.isSymm_one.smul (E:ℂ))
  have hh : (Potential.grid V - (E:ℂ) • 1).IsHermitian :=
    (grid_hermitian V).sub (by simp [Matrix.IsHermitian])
  exact ⟨he.physical (level_pos hg _ _) ⟨hl,hu.trans (by norm_num)⟩ hc hs hh _,
    he.start (advance_before s _ _ _ ξ)⟩

theorem outgoing_ordinary {r : s.live → ℂ} (hg : 0 < g) (hj : startDepth g ≤ j) :
    (ordinary s g E j r ξ).outgoing =
      activeState (Potential.grid (s.advance g j m ξ).V - (E:ℂ) • 1)
        s.live r (level g (j+1) m) := by
  unfold ordinary SplitSweep.outgoing
  rw [split_exit_matrix (fraction_scale hg hj m)]
  rfl

theorem ordinary_estimates {C B : ℝ} (hC : 1 ≤ C) (hB : 0 < B) :
    ∃ t₀ > 0, ∀ {d m j : ℕ} {g E : ℝ} (s : Potential (Torus d m))
      (r : s.live → ℂ) (ξ : Torus d m → ℝ),
    0 < g → startDepth g ≤ j → j ≤ m →
    let t := level g j m
    let t' := level g (j+1) m
    let B₀ := Potential.grid s.V - (E:ℂ) • 1
    let old := activeState B₀ s.live r t
    let new := activeState (Potential.grid (s.advance g j m ξ).V - (E:ℂ) • 1) s.live r t'
    let D := ordinary s g E j r ξ
    t < t₀ → Entry B₀ s.live r t C →
    (∀ i, old.fourthRow t Finset.univ i ≤ rowCap t) →
    ∀ (σ : ℕ → Option s.live) (N : ℕ), FreshOrder σ N → kept σ N = ∅ →
    (∀ k ≤ N, D.Budget σ k) → D.ReserveBudget σ N B →
    ‖new.K t'‖ ≤ ‖old.K t‖ + power t (S45.delta / 10) ∧
    (∀ i, ‖new.g i i - r i‖ ≤ 20 * (2*C)^3 * power t beta) ∧
    (∀ i, new.fourthRow t' Finset.univ i < (7/10) * rowCap t') := by
  obtain ⟨u,hu,hdiag⟩ := SplitSweep.final_estimate hC
  obtain ⟨v,hv,hkernel⟩ := SplitSweep.outgoing_kernel hC
  obtain ⟨w,hw,hrow⟩ := AgentS45.endpoint_margin_proof B hB
  refine ⟨min u (min v w),lt_min hu (lt_min hv hw),?_⟩
  intro d m j g E s r ξ hg hj hm t t' B₀ old new D ht he hr σ N hf hdone hbudget hres
  rw [lt_min_iff,lt_min_iff] at ht
  obtain ⟨hp,hstart⟩ := physical_ordinary (ξ := ξ) hg hj hm hC he
  have hok : D.Successful := ⟨σ,N,hf,hdone,hbudget⟩
  have heq : D.outgoing = new := outgoing_ordinary hg hj
  have hlevel : D.θ * D.t = t' := fraction_scale hg hj m
  have hbefore := advance_before s g E j ξ
  have hbase : (D.base Finset.univ).g = old.g := split_start_matrix hbefore
  have hold : (D.base Finset.univ).K D.t = old.K t := by
    rw [State.K,State.h,hbase]; rfl
  have hK := hkernel _ D hp ht.2.1 hstart hok
  rw [hlevel,heq,hold] at hK
  refine ⟨hK,?_,?_⟩
  · intro i
    rw [← heq]
    exact (hdiag _ D hp ht.1 hstart hok i).1
  · have hrows : ∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t :=
      split_rows hbefore hr
    have hu' : D.θ ≤ 5/8 := (fraction_bounds hg hj hm).2
    have htr := hrow D.t D.θ hp.ht ht.2.2 hp.range.1 hu'
    have hfr := hp.outgoing_rows hstart hf hdone hrows hres
    change ∀ i, D.outgoing.fourthRow (D.θ * D.t) Finset.univ i ≤ _ at hfr
    rw [hlevel,heq] at hfr
    have hmargin := htr.1
    rw [hlevel] at hmargin
    exact fun i => (hfr i).trans_lt hmargin

end Anderson.Sweep
