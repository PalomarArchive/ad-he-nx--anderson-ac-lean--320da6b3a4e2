module

public import General.InitialForm

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial charge estimates on the actual torus. The ambient comparison
uses exactly the inverse nearest-neighbour energy on the full torus. -/
noncomputable section
namespace Anderson.Sweep.Data
open AndersonAC AndersonAC.S45 OAI.Anderson Matrix
open scoped Matrix.Norms.L2Operator

variable {d m : ℕ}

def lattice (d m : ℕ) : Form (Torus d m) :=
  S78.inverseEnergy Finset.univ (S78.gradientEnergy (S78.nnGraph d m))

def coarse (d m : ℕ) (t : ℝ) : Form (Torus d m) :=
  fun y => l2sq y + t * lattice d m y

theorem lattice_nonneg (y : Torus d m → ℝ) : 0 ≤ lattice d m y := by
  let f : (Torus d m → ℝ) → ℝ := fun z =>
    2 * (∑ i, y i * z i) - S78.gradientEnergy (S78.nnGraph d m) z
  change 0 ≤ sSup (Set.range f)
  by_cases hb : BddAbove (Set.range f)
  · have hz : f 0 = 0 := by simp [f,S78.gradientEnergy]
    exact hz ▸ le_csSup hb (Set.mem_range_self (f := f) 0)
  · rw [Real.sSup_of_not_bddAbove hb]

theorem initial_from_stage (D : Data (Torus d m))
    {A g cP CP cL CL C₀ : ℝ} {s : S78.Endpoint (Torus d m)}
    (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hA : 1 ≤ A)
    (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m) (ht : initial g m ≤ 1)
    (hCL : CL ≤ A) (he : D.t = initial g m)
    (hb : D.Broad A) (hr : D.Ready) (hc : ‖D.initialState.K D.t‖ ≤ 1 / 3)
    (ha : s.active = Finset.univ) (hi : s.g = D.initialState.g)
    (h : S78.StageBounds d m (startDepth g) (startDepth g) (Scales.factor g)
      cP CP cL CL C₀ s D.r)
    (hf : ∀ y, neutral y → lattice d m y ≤
      A * power (l1 y) (4 / 3) * power (l2sq y) (1 / 3)) :
    D.Initial A (lattice d m) (coarse d m D.t) := by
  have heq : S78.stageScale (Scales.factor g) (startDepth g) m = D.t :=
    (Split.start_scale g m).trans he.symm
  unfold S78.StageBounds at h
  dsimp only at h
  rw [heq] at h
  refine ⟨hb,hr,hc,D.initial_kernel ha hi h.2.2.2.1,?_,fun y _ => lattice_nonneg y,hf,?_,?_⟩
  · intro y hy
    have hy' : S78.neutral s.active y := by
      rw [ha]
      exact ⟨by simp,hy⟩
    have hh := (h.2.2.2.2.2.2 y hy').2.2
    rw [D.initial_dual ha hi,ha,show 0.005 * S78.delta = kappa by
      norm_num [S78.delta,kappa,S45.delta]] at hh
    exact hh.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL D.ht.le)
        (lattice_nonneg y)) _)
  · intro y hy
    unfold coarse
    apply add_le_add_right
    refine (mul_le_mul_of_nonneg_left (hf y hy) D.ht.le).trans_eq ?_
    ring
  · rw [he]
    exact Split.initial_volume hd hg hs hA hn hm ht

end Anderson.Sweep.Data
