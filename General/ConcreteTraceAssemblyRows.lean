module

public import General.ConcreteComparisonFrozen
public import General.FarRows
public import AndersonAC.AgentS78.SweepJoin

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The inverse-row estimate at every committed clearing endpoint.
The input includes the actual scale and terminal-metric decay of the
committed endpoints. No row estimate for the inverse of the lag system
is assumed. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Matrix AndersonAC AndersonAC.S78 AndersonAC.AgentS78
open scoped Matrix.Norms.L2Operator

variable {d m k : ℕ} {t b : ℝ} {r : Torus d m → ℂ}

theorem active_K {s : Endpoint (Torus d m)} (hs : IsDampedEndpoint s r t) :
    ‖(blockState s r).K t‖ = Kn s t := by
  rw [Kn,matrixNorm_eq_l2]
  let K := squareKernel (normalizedInverse s t)
  exact norm_submatrix_of_support (fun i : s.active => i.val) Subtype.val_injective K (by
    intro i j h
    have hij : i ∉ s.active ∨ j ∉ s.active := by
      rcases h with hi|hj
      · exact Or.inl (fun h => hi ⟨i,h⟩ rfl)
      · exact Or.inr (fun h => hj ⟨j,h⟩ rfl)
    simp [K,squareKernel,normalizedInverse,hs.2.1 i j hij])

theorem assembly_far (I : AssemblyInput d m k t b r) (a : Fin (k+1))
    {H : ℝ} (h₁ : 4 ≤ H) (h₂ : 4/I.c ≤ H) (h₃ : I.C ≤ H)
    (i j : (I.state a).active)
    (hfar : H * S45.power t (-2) < physicalDistance d m i.val j.val) :
    ‖(blockState (I.state a) r).h t i j‖ ≤ H / Real.sqrt t *
      Real.exp (-t * physicalDistance d m i.val j.val / H) := by
  obtain ⟨ht,ht1,_,_,hc,_⟩ := I.positive
  have hp : 0 < H := by linarith
  let z := physicalDistance d m i.val j.val
  let x := max (z/2 - t^(-1.03:ℝ)) 0
  have hx : 0 ≤ x := le_max_right _ _
  have hle : z ≤ 4*x := by
    have hu : t ^ (-1.03 : ℝ) ≤ S45.power t (-2) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
    have hmet : z/2 - t^(-1.03:ℝ) ≤ x := le_max_left _ _
    have hr := mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ S45.power t (-2) from Real.rpow_nonneg ht.le _)
    change H * S45.power t (-2) < z at hfar
    linarith
  have hcoef := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h₂) hx
  have hdec := mul_le_mul_of_nonneg_left (hle.trans hcoef) ht.le
  refine (I.resolventDecay a i j).trans
    (mul_le_mul (div_le_div_of_nonneg_right h₃ (Real.sqrt_nonneg _))
      (Real.exp_le_exp.mpr ((le_div_iff₀ hp).mpr ?_)) (Real.exp_nonneg _) (by positivity))
  change -I.c * t * x * H ≤ -t * z
  linarith

theorem assembly_rows (d : ℕ) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ B > (0:ℝ), ∃ t₀ > 0, ∀ {m k : ℕ} {t b : ℝ} {r : Torus d m → ℂ}
      (I : AssemblyInput d m k t b r) (a : Fin (k+1)),
    I.C = C → I.c = c → t < t₀ → Kn (I.state a) t < 1 / 2 →
    (∀ i ∈ (I.state a).active, ‖(I.state a).g i i - r i‖ ≤ t ^ (0.36 * S78.delta)) →
    S45.rowNorm ((blockState (I.state a) r).P t) ≤ B * S45.logFactor t := by
  obtain ⟨B,hB,hshell⟩ := physical_shell d
  let H := max B (max (max 4 (4/c)) C)
  have hh : B ≤ H := le_max_left _ _
  have h₁ : 4 ≤ H := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : 4/c ≤ H := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : C ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have h₀ : 1 ≤ H := hC.trans h₃
  obtain ⟨K,hK,_,_,u,hu,hinv⟩ :=
    AgentS45.Prefix.inverse_row_finite d H (1/2) (0.36*S78.delta) h₀
      (by norm_num) (by norm_num) (by norm_num [S78.delta])
  refine ⟨K,hK,u,hu,?_⟩
  intro m k t b r I a he he' ht hk hlag
  let s := blockState (I.state a) r
  let L := (I.state a).active
  have hp := I.positive.1
  obtain ⟨hsymm,hward⟩ := ward_of_damped (I.state a) r t hp.le (I.physical a) (Equiv.refl ↥L)
  have hpb (i : L) : 1/H ≤ s.p i ∧ s.p i ≤ H := by
    have hl := ((div_le_iff₀ hc).mp h₂)
    have hlow : 1/H ≤ c := (div_le_iff₀' (by linarith : 0 < H)).mpr (by linarith)
    obtain ⟨hl',hu',_⟩ := I.damping i.val
    rw [he'] at hl'
    rw [he] at hu'
    exact ⟨hlow.trans hl',hu'.trans h₃⟩
  have hw : s.F t *ᵥ s.p = s.q := by
    funext i
    simpa only [S45.State.F,S45.entryAbsSquare,Matrix.mulVec,dotProduct,mul_comm] using
      AgentS45.ward_diag_row t s hward i
  have hq (i : L) : |s.q i - s.p i| ≤ H * S45.power t (0.36*S78.delta) := by
    have hy := Complex.abs_im_le_norm (s.g i i - s.r i)
    rw [Complex.sub_im] at hy
    exact (hy.trans (hlag i.val i.property)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) h₀)
  have hk' : ‖s.K t‖ ≤ 1/2 := (active_K (I.physical a)).le.trans hk.le
  exact (hinv L t s _ hp ht (restrict_shell L (hshell H hh m)) hk' hsymm hpb hw hq
    (assembly_far I a h₁ (by rwa [he']) (by rwa [he]))).2.1

end Anderson.Scheduling.Recenter
