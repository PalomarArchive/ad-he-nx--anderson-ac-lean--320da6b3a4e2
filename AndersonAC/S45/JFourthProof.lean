module

public import AndersonAC.S45.JParts.Stack

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Adapted from S45/JFourthProof by Yao Xu (Apache 2.0).
-- The estimates are separated to allow variable bounds on the inputs.
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AndersonAC.AgentS45

open AndersonAC.S45

/-- Adjoint stack transfers to the conjugate vector by complex symmetry. -/
theorem Jmodel_adjoint_l2sq {P : Type*} [Fintype P] [DecidableEq P]
    (h : CMat P) (x : P) (a b : ℂ) (u : P → ℂ)
    (hsym : ∀ i j, h j i = h i j) :
    l2sq (((Jmodel h x a b)ᴴ) *ᵥ u)
      = l2sq ((Jmodel h x a b) *ᵥ (fun j => star (u j))) := by
  classical
  have hsymM : ∀ i j, (Jmodel h x a b) j i = (Jmodel h x a b) i j :=
    fun i j => Jmodel_apply_symm h x a b hsym i j
  have hnc : ∀ z : ℂ, ‖star z‖ = ‖z‖ := fun z => by simp
  have e : ∀ i, (((Jmodel h x a b)ᴴ) *ᵥ u) i
      = star (((Jmodel h x a b) *ᵥ (fun j => star (u j))) i) := by
    intro i
    show (∑ j, ((Jmodel h x a b)ᴴ) i j * u j)
      = star (∑ j, (Jmodel h x a b) i j * star (u j))
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.conjTranspose_apply, hsymM i j, star_mul, star_star,
      mul_comm]
  simp only [l2sq]
  apply Finset.sum_congr rfl
  intro i _
  rw [e i, hnc]

/-- Full Lemma 4.4: mean plus both square stacks. -/
theorem J_bounds_proof : ∀ (C : ℝ), 1 ≤ C → ∃ C' > 0, ∃ t0 > 0,
    ∀ (n Ω : Type) [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℝ) (s : State n)
    (Λplus Wstar : Form n) (S : Finset n) (ξ : n → Ω → ℝ),
    t < t0 → Prestate t C Λplus Wstar s → (∀ x ∈ S, MomentLaw μ t C (ξ x)) →
    ‖∑ x ∈ S, ∫ ω, Jinc t s x (ξ x ω) ∂μ‖
      ≤ C' * AndersonAC.S45.power t AndersonAC.S45.beta ∧
    (∀ z : n → ℝ, (∀ x ∈ S, |z x| ≤ C * Real.sqrt t) → ∀ u : n → ℂ,
      (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u)) +
      (∑ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u)) ≤
        C' * AndersonAC.S45.power t (AndersonAC.S45.delta / 2) * l2sq u) := by
  intro C hC
  obtain ⟨M1, hM1pos, tM, htM, hmean⟩ := J_bounds_mean C hC
  obtain ⟨C1, hC1pos, tS, htS, hstack⟩ := J_stack_one C hC
  have hmaxpos : 0 < max M1 C1 := lt_of_lt_of_le hM1pos (le_max_left _ _)
  refine ⟨2 * max M1 C1, mul_pos (by norm_num) hmaxpos,
    min tM tS, lt_min htM htS, ?_⟩
  intro n Ω instF instD instM μ instP t s Λplus Wstar S ξ htt hs hLaw
  classical
  have httM : t < tM := lt_of_lt_of_le htt (min_le_left _ _)
  have httS : t < tS := lt_of_lt_of_le htt (min_le_right _ _)
  have hpowB : 0 ≤ AndersonAC.S45.power t AndersonAC.S45.beta :=
    (Real.rpow_pos_of_pos hs.scale.1 _).le
  have hpowD : 0 ≤ AndersonAC.S45.power t (AndersonAC.S45.delta / 2) :=
    (Real.rpow_pos_of_pos hs.scale.1 _).le
  have hM1le : M1 ≤ 2 * max M1 C1 := by
    have h1 : M1 ≤ max M1 C1 := le_max_left _ _
    have h2 : 0 ≤ max M1 C1 := le_trans hM1pos.le h1
    linarith
  have hC1le : C1 + C1 ≤ 2 * max M1 C1 := by
    have h1 : C1 ≤ max M1 C1 := le_max_right _ _
    linarith
  constructor
  · calc ‖∑ x ∈ S, ∫ ω, Jinc t s x (ξ x ω) ∂μ‖
        ≤ M1 * AndersonAC.S45.power t AndersonAC.S45.beta :=
          hmean n Ω μ t s Λplus Wstar S ξ httM hs hLaw
      _ ≤ (2 * max M1 C1) * AndersonAC.S45.power t AndersonAC.S45.beta :=
          mul_le_mul_of_nonneg_right hM1le hpowB
  · intro z hz u
    have h1 : (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u))
        ≤ C1 * AndersonAC.S45.power t (AndersonAC.S45.delta / 2) * l2sq u :=
      hstack n t s Λplus Wstar S z u httS hs hz
    have hsymh : ∀ i j, s.h t j i = s.h t i j :=
      fun i j => State_h_symm s t hs.symmetric i j
    have hadj : ∀ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u)
        = l2sq (Jinc t s x (z x) *ᵥ (fun j => star (u j))) := by
      intro x hx
      have hJ : Jinc t s x (z x)
          = Jmodel (s.h t) x (-2 * gamma t s x (z x))
            (gamma t s x (z x) ^ 2 - (1 - s.K t x x)⁻¹) :=
        Jinc_eq_model t s x (z x)
      rw [hJ]
      exact Jmodel_adjoint_l2sq (s.h t) x _ _ _ hsymh
    have h2 : (∑ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u))
        ≤ C1 * AndersonAC.S45.power t (AndersonAC.S45.delta / 2) * l2sq u := by
      have hconj : l2sq (fun j => star (u j)) = l2sq u := by
        simp only [l2sq]
        apply Finset.sum_congr rfl
        intro j _
        have hnc : ‖star (u j)‖ = ‖u j‖ := by simp
        rw [hnc]
      calc ∑ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u)
          = ∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ (fun j => star (u j))) :=
            Finset.sum_congr rfl fun x hx => hadj x hx
        _ ≤ C1 * AndersonAC.S45.power t (AndersonAC.S45.delta / 2)
            * l2sq (fun j => star (u j)) :=
            hstack n t s Λplus Wstar S z (fun j => star (u j)) httS hs hz
        _ = C1 * AndersonAC.S45.power t (AndersonAC.S45.delta / 2) * l2sq u := by
            rw [hconj]
    calc (∑ x ∈ S, l2sq (Jinc t s x (z x) *ᵥ u)) +
        (∑ x ∈ S, l2sq ((Jinc t s x (z x))ᴴ *ᵥ u))
        ≤ C1 * AndersonAC.S45.power t (AndersonAC.S45.delta / 2) * l2sq u
        + C1 * AndersonAC.S45.power t (AndersonAC.S45.delta / 2) * l2sq u :=
          add_le_add h1 h2
      _ = (C1 + C1) * AndersonAC.S45.power t (AndersonAC.S45.delta / 2)
          * l2sq u := by ring
      _ ≤ (2 * max M1 C1) * AndersonAC.S45.power t (AndersonAC.S45.delta / 2)
          * l2sq u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC1le hpowD) (l2sq_nonneg u)

end AndersonAC.AgentS45
