module

public import General.ConcreteComparisonFrozen

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The active reset leaves the Schur matrix untouched. We return to ambient
coordinates using the padding identities in AgentS78.ResetJoin.
-/
noncomputable section
namespace Anderson.Scheduling.Recenter
open AndersonAC AgentS78 S78

variable {d m : ℕ} {t A B C : ℝ} {s : Endpoint (Torus d m)} {r : Torus d m → ℂ}

def recovered (s : Endpoint (Torus d m)) (r : Torus d m → ℂ) (ζ : s.active → ℂ) (t : ℝ) :
    Endpoint (Torus d m) :=
  ⟨s.active, s.M, padM s.active (resetInverse (S45.restrict s.M s.active)
    ((fun i => r i.val) + ζ) t)⟩

theorem frozen_inverse (h : IsDampedEndpoint s r t) :
    s.g = padM s.active (resetInverse (S45.restrict s.M s.active) (fun i => r i.val) t) :=
  g_eq_padM_resetInverse s r t h

theorem frozen_block (h : IsDampedEndpoint s r t) :
    S45.restrict s.g s.active =
      resetInverse (S45.restrict s.M s.active) (fun i => r i.val) t :=
  (Matrix.inv_eq_right_inv h.2.2.1).symm

theorem recovered_damped (h : IsDampedEndpoint s r t) {ζ : s.active → ℂ}
    (ht : 0 < t) (hA : 0 < A) (hl : ∀ i : s.active, A ≤ (((fun i : s.active => r i.val) + ζ) i).im) :
    IsDampedEndpoint (recovered s r ζ t) (r + padV s.active ζ) t := by
  let M := S45.restrict s.M s.active
  let u := (fun i : s.active => r i.val) + ζ
  have hh : M.IsHermitian := SolS78.real_symmetric_hermitian M (fun i j => h.1 i.val j.val)
  have he : (fun i : s.active => (r + padV s.active ζ) i.val) = u := by
    funext a
    simp [padV,a.property,u]
  have hi := SolS78.damped_isUnit M u t A hh ht hA hl
  refine ⟨h.1, ?_, ?_⟩
  · intro i j hij
    change i ∉ s.active ∨ j ∉ s.active at hij
    rcases hij with h₁ | h₂
    · simp [recovered,padM,h₁]
    · simp [recovered,padM,h₂]
  · change (M - (t : ℂ) • Matrix.diagonal (fun i : s.active => (r + padV s.active ζ) i.val)) *
        S45.restrict (padM s.active (resetInverse M u t)) s.active = 1 ∧
      S45.restrict (padM s.active (resetInverse M u t)) s.active *
        (M - (t : ℂ) • Matrix.diagonal (fun i : s.active => (r + padV s.active ζ) i.val)) = 1
    rw [he, S45.restrict, padM_submatrix]
    exact ⟨Matrix.mul_nonsing_inv _ hi, Matrix.nonsing_inv_mul _ hi⟩

theorem recovered_kernel (h : Frozen A t s r) (hA : 0 < A) {ζ : s.active → ℂ}
    (ho : ResetOutput (S45.restrict s.M s.active) (fun i => r i.val) ζ t B)
    (hsmall : B * ‖ζ‖ < 1) :
    constantKernel s.active (endpointEnergy (recovered s r ζ t) (r + padV s.active ζ) t) := by
  intro f
  have hp : ∀ i ∈ s.active, 0 ≤ (r i).im := fun i hi =>
    (one_div_pos.mpr hA).le.trans (h.broad i hi).2
  have nn : 0 ≤ endpointEnergy s r t f := wardEnergy_nonneg s.active _ hp _ f
  let M := S45.restrict s.M s.active
  let u := fun i : s.active => r i.val
  have h₁ : endpointEnergy s r t f = wardEnergy Finset.univ (fun i => (u i).im)
      ((Real.sqrt t : ℂ) • resetInverse M u t) (fun i : s.active => f i.val) := by
    rw [endpointEnergy, normalizedInverse, frozen_inverse h.damped, wardEnergy_padM]
  have h₂ : endpointEnergy (recovered s r ζ t) (r + padV s.active ζ) t f =
      wardEnergy Finset.univ (fun i => ((u + ζ) i).im)
        ((Real.sqrt t : ℂ) • resetInverse M (u + ζ) t) (fun i : s.active => f i.val) := by
    change wardEnergy s.active (fun i => ((r + padV s.active ζ) i).im)
      ((Real.sqrt t : ℂ) • padM s.active (resetInverse M (u + ζ) t)) f = _
    rw [wardEnergy_padM]
    congr 2
    funext i
    simp [padV,i.property,u]
  rw [← h.kernel f, h₁, h₂]
  rw [h₁] at nn
  obtain ⟨hl,hu⟩ := ho.2.2.2.2.2 (fun i : s.active => f i.val)
  change (1 - B * ‖ζ‖) * wardEnergy Finset.univ (fun i => (u i).im)
      ((Real.sqrt t : ℂ) • resetInverse M u t) (fun i : s.active => f i.val) ≤ _ at hl
  constructor
  · intro hz
    rw [hz] at hl
    exact le_antisymm (nonpos_of_mul_nonpos_right hl (sub_pos.mpr hsmall)) nn
  · intro hz
    have H : (1 - B * ‖ζ‖) * endpointEnergy s r t f ≤
        endpointEnergy (recovered s r ζ t) (r + padV s.active ζ) t f ∧
        endpointEnergy (recovered s r ζ t) (r + padV s.active ζ) t f ≤
        (1 + B * ‖ζ‖) * endpointEnergy s r t f := by
      rw [h₁,h₂]
      exact ⟨hl,hu⟩
    rw [h₁,h₂,hz,mul_zero,mul_zero] at H
    exact le_antisymm H.2 H.1

theorem recovered_rows (h : Frozen A t s r) {ζ : s.active → ℂ} (hB : 0 < B)
    (ht : 0 < t) (hζ : ‖ζ‖ ≤ t ^ (0.35 * S78.delta))
    (hrow : B * t ^ (0.10 * S78.delta) ≤ 1 / 20)
    (ho : ResetOutput (S45.restrict s.M s.active) (fun i => r i.val) ζ t B) (i : Torus d m) :
    rowFour (normalizedInverse (recovered s r ζ t) t) i ≤ t ^ (1 + S78.delta) := by
  let M := S45.restrict s.M s.active
  let u := fun i : s.active => r i.val
  change rowFour ((Real.sqrt t : ℂ) • padM s.active (resetInverse M (u + ζ) t)) i ≤ _
  by_cases hi : i ∈ s.active
  · rw [rowFour_smul_padM s.active _ _ ⟨i,hi⟩]
    have hh := h.rows i hi
    rw [normalizedInverse, frozen_inverse h.damped, rowFour_smul_padM s.active _ _ ⟨i,hi⟩] at hh
    exact rowFour_reset_le _ _ _ t B ‖ζ‖ ht hζ hB.le hh (ho.2.2.2.1 ⟨i,hi⟩) hrow
  · rw [rowFour_smul_padM_out s.active _ _ i hi]
    exact Real.rpow_nonneg ht.le _

end Anderson.Scheduling.Recenter
