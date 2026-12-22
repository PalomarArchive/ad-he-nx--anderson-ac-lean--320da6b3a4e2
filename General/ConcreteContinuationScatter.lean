module

public import General.ConcreteContinuationRecurrence
public import AndersonAC.S6.CoreSchur
public import AndersonAC.S6Compl.CompletionBounds
public import AndersonAC.AgentS78.PadNorm
public import AndersonAC.AgentS78.SweepJoin

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Restriction of the scattering matrix to the remaining sites is a
symmetric contraction for both physical endpoints and terminal heat
states. Uses the coisometry argument of AndersonAC.S6.CoreSupport. -/
noncomputable section
namespace Anderson.Sweep.HeatChange
open Matrix AndersonAC AndersonAC.S6
open scoped Matrix Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {t : ℝ} {a : I → ℂ} {g : Matrix I I ℂ} {A : Finset I}

def Regular (A : Finset I) (t : ℝ) (a : I → ℂ) (g : Matrix I I ℂ) : Prop :=
  let T := S45.restrict (scattering t a g) A
  T.IsSymm ∧ ‖T‖ ≤ 1

theorem compression_norm (f : J → I) (hf : Function.Injective f) (M : Matrix I I ℂ) :
    ‖M.submatrix f f‖ ≤ ‖M‖ := by
  have hp := AgentS78.norm_inclMat_le f hf
  rw [← AgentS78.inclMat_block]
  calc
    _ ≤ ‖(AgentS78.inclMat f)ᴴ * M‖ * ‖AgentS78.inclMat f‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖(AgentS78.inclMat f)ᴴ * M‖ := mul_le_of_le_one_right (norm_nonneg _) hp
    _ ≤ ‖(AgentS78.inclMat f)ᴴ‖ * ‖M‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Matrix.l2_opNorm_conjTranspose]; exact hp)

theorem Regular.compress (h : Regular A t a g) (f : J → I) (hf : Function.Injective f)
    (R : Finset J) (hr : ∀ i ∈ R, f i ∈ A) :
    Regular R t (fun i => a (f i)) (g.submatrix f f) := by
  let e : R → A := fun i => ⟨f i,hr i i.property⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hm : S45.restrict (scattering t (fun i => a (f i)) (g.submatrix f f)) R =
      (S45.restrict (scattering t a g) A).submatrix e e := by
    ext i j
    simp [S45.restrict,scattering,scatteringOfDamping,sqrtDamping,imagDamping,
      Matrix.one_apply,hf.eq_iff,e]
  unfold Regular
  rw [hm]
  exact ⟨h.1.submatrix e,(compression_norm e he _).trans h.2⟩

theorem regular_of_unit {S : Matrix A A ℂ}
    (he : S45.restrict (scattering t a g) A = S)
    (hs : S.IsSymm) (hu : S * Sᴴ = 1) : Regular A t a g := by
  unfold Regular
  rw [he]
  refine ⟨hs,?_⟩
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Sᴴ
  rw [Matrix.conjTranspose_conjTranspose, hu, Matrix.l2_opNorm_conjTranspose] at h
  have h₁ : ‖(1 : Matrix A A ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM,map_one]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg S]

theorem scatter_restrict (A : Finset I) (t : ℝ) (a : I → ℂ) (g : Matrix I I ℂ) :
    S45.restrict (scattering t a g) A =
      scattering t (fun i : A => a i) (S45.restrict g A) := by
  ext i j
  simp [S45.restrict,scattering,scatteringOfDamping,sqrtDamping,imagDamping,
    Matrix.one_apply,Subtype.val_inj]

theorem regular_endpoint {s : S78.Endpoint I} (hp : S78.IsDampedEndpoint s a t)
    (ha : ∀ i, 0 < (a i).im) : Regular s.active t a s.g := by
  let M := S45.restrict s.M s.active
  have hsymm : M.IsSymm := Matrix.IsSymm.ext (fun i j => (hp.1 _ _).1)
  have hreal (i j) : (M i j).im = 0 := (hp.1 _ _).2
  obtain ⟨hs,hu⟩ := SolS6.scattering_from_inverse M (S45.restrict s.g s.active) t
    (fun i => a i.val) hsymm hreal (fun i => (ha i).le) hp.2.2
  exact regular_of_unit (scatter_restrict _ _ _ _) hs hu

theorem regular_trial {B : Finset I} {s : TrialState B} (ht : 0 < t)
    (ha : ∀ i, 0 < (a i).im)
    (hg : ∀ i j : s.active, s.hatG i j = trialInverse t a s i j) :
    Regular s.active t a s.hatG := by
  have he : S45.restrict s.hatG s.active = trialInverse t a s := Matrix.ext hg
  have hi := SolS6.damped_det_unit s.M s.symmetric t ht
    (fun i => a i.val) (fun i => ha i)
  have hsymm : (s.M.map Complex.ofReal).IsSymm := by
    ext i j
    simp [s.symmetric.apply i j]
  obtain ⟨hs,hu⟩ := SolS6.scattering_from_inverse (s.M.map Complex.ofReal) (trialInverse t a s)
    t (fun i => a i.val) hsymm (fun _ _ => by simp) (fun i => (ha i).le)
    ⟨Matrix.mul_nonsing_inv _ hi,Matrix.nonsing_inv_mul _ hi⟩
  exact regular_of_unit (by rw [scatter_restrict,he]) hs hu

end Anderson.Sweep.HeatChange
