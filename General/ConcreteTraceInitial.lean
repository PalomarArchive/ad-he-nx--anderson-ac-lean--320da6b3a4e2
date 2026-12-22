module

public import General.ConcreteTraceStage
public import General.DualTransport

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial conditions after a preliminary deletion. The slightly
larger diagonal coefficient is needed only before the first split.
The subsequent scale ratio supplies room to recover coefficient one. -/
noncomputable section
namespace Anderson.Sweep
open AndersonAC AndersonAC.S78

def InitialBounds (d m n₀ n : ℕ) (u cP CP cL CL C₀ : ℝ)
    (s : Endpoint (Torus d m)) (r : Torus d m → ℂ) : Prop :=
  let t := stageScale u n m
  let b := stageScale u n₀ m * t
  let X := inverseEnergy s.active (endpointEnergy s r t)
  let Λ := inverseEnergy Finset.univ (gradientEnergy (nnGraph d m))
  (∀ i ∈ s.active, s.g i i = r i ∧ cP ≤ (r i).im ∧ (r i).im ≤ CP ∧ ‖r i‖ ≤ CP) ∧
  (∀ i, rowFour (normalizedInverse s t) i ≤ t ^ (1 + S78.delta)) ∧
  matrixNorm (squareKernel (normalizedInverse s t)) ≤ 1 / 3 ∧
  constantKernel s.active (endpointEnergy s r t) ∧
  Fintype.card (Torus d m) ≤ 2 * s.active.card ∧
  (∀ x y, physicalDistance d m x y / 2 - t ^ (-1.03 : ℝ) ≤
    terminalDistance (nnGraph d m) (Finset.univ \ s.active) x y) ∧
  (∀ y, neutral s.active y → cL * b * Λ y ≤ X y ∧
    X y ≤ C₀ * (∑ i ∈ s.active, (y i) ^ 2) + CL * b * Λ y ∧
    X y ≤ (1 + 1.1 * t ^ (0.005 * S78.delta)) * (∑ i ∈ s.active, (y i) ^ 2 / (r i).im ^ 2) + CL * t * Λ y)

theorem initial_of_stage {d m n₀ j : ℕ} {u cP CP cL CL C₀ : ℝ}
    {s : Endpoint (Torus d m)} {r : Torus d m → ℂ}
    (hscale : 0 ≤ stageScale u j m) (h : StageBounds d m n₀ j u cP CP cL CL C₀ s r) :
    InitialBounds d m n₀ j u cP CP cL CL C₀ s r := by
  obtain ⟨hd,hr,hk,hker,hsize,hmetric,hcomp⟩ := h
  refine ⟨hd,hr,hk,hker,hsize,hmetric,?_⟩
  intro y hy
  obtain ⟨hl,hu,hs⟩ := hcomp y hy
  refine ⟨hl,hu,hs.trans (add_le_add (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => by positivity)) le_rfl)⟩
  have ht : 0 ≤ stageScale u j m ^ (0.005 * S78.delta) := Real.rpow_nonneg hscale _
  linarith

theorem compare_endpoint {I : Type} [Fintype I] [DecidableEq I]
    (s : Endpoint I) (r : I → ℂ) {t ε : ℝ} (ht : 0 ≤ t)
    (hs : IsDampedEndpoint s r t) {M : S45.RMat I}
    (h : Comparison M s.active ((AgentS78.toS45 s r (Equiv.refl ↥s.active)).D t) ε)
    (y : I → ℝ) (hy : neutral s.active y) :
    S45.dualForm (S45.qform M) y / (1+ε) ≤ inverseEnergy s.active (endpointEnergy s r t) y ∧
    inverseEnergy s.active (endpointEnergy s r t) y ≤ S45.dualForm (S45.qform M) y / (1-ε) := by
  let e := Equiv.refl ↥s.active
  obtain ⟨hsymm,hward⟩ := AgentS78.ward_of_damped s r t ht hs e
  have hcmp := h.2 _ (AgentS78.neutral_to_S45 s.active e y hy)
  have he : (fun i => if hi : i ∈ s.active then y (e ⟨i,hi⟩).val else 0) = y := by
    funext i
    by_cases hi : i ∈ s.active
    · simp [e,hi]
    · simp [hi,hy.1 i hi]
  rw [he] at hcmp
  rw [AgentS78.inverseEnergy_eq_S45X s r t e hsymm hward]
  exact hcmp

end Anderson.Sweep
