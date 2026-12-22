module

public import General.ConcreteContinuationAffine
public import General.ConcreteContinuationFourier

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A physical split is returned to the full ambient endpoint notation.
Only the active Schur block is inverted. No assumption of nonsingularity
of the inactive block is used in this packaging step. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45 OAI.Anderson AgentS78
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

def packed (B : CMat I) (A : Finset I) (r : I → ℂ) (t : ℝ) : S78.Endpoint I where
  active := A
  M := pad A (SolS78.activeSchur B A)
  g := pad A (activeState B A (fun i => r i.val) t).g

theorem packed_damped {B : CMat I} {A : Finset I} {r : I → ℂ} {t p : ℝ}
    (ht : 0 < t) (hp : 0 < p) (h : B.IsSymm) (hh : B.IsHermitian)
    (hr : ∀ i ∈ A, p ≤ (r i).im) :
    S78.IsDampedEndpoint (packed B A r t) r t := by
  let M := SolS78.activeSchur B A - (t:ℂ) • Matrix.diagonal (fun i : A => r i.val)
  have hu : IsUnit M := SolS9.damped_isUnit _ (hermitian_schur hh A) t p ht hp
    (fun i : A => r i.val) (fun i => hr i.val i.property)
  have hd := M.isUnit_iff_isUnit_det.mp hu
  have he : (activeState B A (fun i => r i.val) t).g = M⁻¹ := by
    have hc : Matrix.diagonal (fun i : A => (t:ℂ) * r i.val) =
        (t:ℂ) • Matrix.diagonal (fun i : A => r i.val) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    simp only [activeState,M,hc]
  refine ⟨real_schur h hh A,?_,?_⟩
  · intro i j hnot
    change i ∉ A ∨ j ∉ A at hnot
    rcases hnot with hi|hj
    · simp [packed,pad,hi]
    · by_cases hi : i ∈ A <;> simp [packed,pad,hj,hi]
  · simp only [packed,final_block,he]
    exact ⟨Matrix.mul_nonsing_inv M hd,Matrix.nonsing_inv_mul M hd⟩

theorem row_exact {B : CMat I} {s : S78.Endpoint I} {r : I → ℂ} {t : ℝ}
    (hs : S78.IsDampedEndpoint s r t)
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active)
    (i : s.active) :
    (activeState B s.active (fun i => r i.val) t).fourthRow t Finset.univ i =
      S78.rowFour (S78.normalizedInverse s t) i.val := by
  rw [State.fourthRow,State.h,activeState_eq hs hM]
  let f := fun j => ‖S78.normalizedInverse s t i.val j‖ ^ 4
  change (∑ j : s.active, f j.val) = ∑ j, f j
  rw [Finset.sum_coe_sort s.active f]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro j _ hj
  simp [f,S78.normalizedInverse,hs.2.1 i.val j (Or.inr hj)]

theorem active_X {B : CMat I} {s : S78.Endpoint I} {r : I → ℂ} {t : ℝ}
    (ht : 0 < t) (hs : S78.IsDampedEndpoint s r t)
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active)
    (y : I → ℝ) :
    S78.inverseEnergy s.active (S78.endpointEnergy s r t) y =
      (activeState B s.active (fun i => r i.val) t).X t (fun i => y i.val) := by
  let e := Equiv.refl ↥s.active
  obtain ⟨hsymm,hward⟩ := ward_of_damped s r t ht.le hs e
  rw [activeState_of_stage hs hM]
  exact inverseEnergy_eq_S45X s r t e hsymm hward y

variable {d m : ℕ} {old : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}
  {B B₀ : CMat (Torus d m)} {ξ : Torus d m → ℝ} {t t' θ : ℝ}

theorem ambient_affine (ht : 0 < t) (ht' : 0 < t') (hθ : θ*t = t')
    (ho : S78.IsDampedEndpoint old r t)
    (hM : S45.restrict old.M old.active = SolS78.activeSchur B₀ old.active)
    (hs : S78.IsDampedEndpoint (packed B old.active r t') r t')
    (hbefore : B₀ = before B old.active ξ θ)
    (ha : (split B old.active (fun i => r i.val) ξ t θ).Affine) :
    ∀ y, S78.neutral old.active y →
    (1 - 2 * t ^ (0.10 * S78.delta)) * stageTarget old r t t' old.active y ≤
      Xof (packed B old.active r t') r t' y ∧
    Xof (packed B old.active r t') r t' y ≤
      (1 + 2 * t ^ (0.10 * S78.delta)) * stageTarget old r t t' old.active y := by
  let D := split B old.active (fun i => r i.val) ξ t θ
  have he : D.outgoing = activeState B old.active (fun i => r i.val) t' := by
    unfold D SplitSweep.outgoing
    rw [split_exit_matrix hθ]
    rfl
  have hM' : S45.restrict (packed B old.active r t').M old.active =
      SolS78.activeSchur B old.active := final_block _ _
  intro y hy
  let u := fun i : old.active => y i.val
  have hx : Xof (packed B old.active r t') r t' y = D.outgoing.X (D.θ * D.t) u := by
    rw [he,show D.θ * D.t = t' from hθ]
    exact active_X ht' hs hM' y
  have hy' : neutral u := neutral_to_S45 _ (Equiv.refl ↥old.active) _ hy
  have htgt : stageTarget old r t t' old.active y = D.target u := by
    unfold stageTarget Xof SplitSweep.target
    rw [show t'/t = θ from (div_eq_iff ht.ne').mpr hθ.symm,
      active_X ht ho hM,← Finset.sum_coe_sort old.active]
    unfold D
    rw [split_start_state hbefore]
    rfl
  rw [htgt,hx,← power_tenth]
  exact ha u hy'

end Anderson.Sweep
