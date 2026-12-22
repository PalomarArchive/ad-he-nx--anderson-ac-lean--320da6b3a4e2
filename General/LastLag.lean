module

public import General.PhysicalSweep
public import General.LastInverse
public import General.StagePlan

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The last probabilistic step needs the diagonal comparison on
the actual surviving set. Symmetry, reality, invertibility and the
identification of the Schur complement are consequences. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45 AndersonAC.S9

variable {I : Type} [Fintype I] [DecidableEq I]

def DiagonalControl (H : CMat I) (E t : ℝ) (b : CertificateBounds) (A : Finset I) : Prop :=
  Fintype.card I ≤ 2 * A.card ∧
  ∃ r : I → ℂ, (∀ i ∈ A, ‖r i‖ ≤ b.B ∧ b.pMin ≤ (r i).im ∧ (r i).im ≤ b.pMax) ∧
    ∀ i ∈ A, ‖(matrix (H - (E : ℂ) • 1) (fun x => (t:ℂ) * r x) A)⁻¹ i i - r i‖ ≤
      b.pMin - b.qMin

theorem DiagonalControl.endpoint {H : CMat I} {E t : ℝ} {b : CertificateBounds} {A : Finset I}
    (h : DiagonalControl H E t b A) (ht : 0 < t) (hs : H.IsSymm) (hh : H.IsHermitian)
    (hi : allPrincipalInvertible H E) : EndpointControl H E t b := by
  obtain ⟨hl,r,hr,hg⟩ := h
  have hsym := hs.sub (Matrix.isSymm_one.smul (E:ℂ))
  have hherm : (H - (E:ℂ) • 1).IsHermitian := hh.sub (by simp [Matrix.IsHermitian])
  refine ⟨finalEndpoint _ r t A,r,
    final_damped ht b.pMin_pos hsym hherm (complement_unit hi A) (fun i hi => (hr i hi).2.1),
    final_block _ _,hl,hr,?_⟩
  intro i hi
  change i ∈ A at hi
  simpa [finalEndpoint,mask,pad,S45.restrict,hi] using hg i hi

end Anderson.Sweep

namespace Anderson.Scheduling
open Split Sweep MeasureTheory AndersonAC OAI.Anderson

variable {P : Law} {d m : ℕ} {H g Ch : ℝ} {W : Split P (rarity d)}
variable (S : Stages W H Ch g m) (E : ℝ) (b : S9.CertificateBounds)

def FinalTest (J : Finset ℕ) :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (S.states m ω).pending = ∅ → (∀ i ∈ J, ω ∉ S.process.event i) →
    DiagonalControl (W.physical d m g ω) E (height g m) b (S.states m ω).live

def finish_of_diagonal (hg : 0 < g) (hm : startDepth g ≤ m) (J : Finset ℕ)
    (hJ : (J.card : ℝ) ≤ ((m:ℝ)+1) * (4:ℝ)^(20*d*m))
    (hlate : ∀ i ∈ J, m/2 ≤ S.process.scale i)
    (h : FinalTest S E b J) : Finish S E b where
  extra := J
  bound := hJ
  after := hlate
  endpoint := by
    filter_upwards [h,S.tracks hg hm,W.exact_matrix (ranks capacity) d m g] with ω hw hs he
    intro s V hi hp hpass
    have hh := SolS9.periodicHamiltonian_isHermitian_proof d m (g*P.R) (W.trueConfig d m ω)
    rw [he] at hh
    have hv : V = W.physical d m g ω := Potential.final_grid hs hp
    rw [hv] at hi ⊢
    exact (hw hp hpass).endpoint (by unfold height; positivity)
      (W.physical_symm d m g ω) hh hi

end Anderson.Scheduling
