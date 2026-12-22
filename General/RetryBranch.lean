module

public import General.RetryIndex
public import General.BranchCover

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A retry need not have the same addressing scheme as its
predecessor. The retained set may be split into countably many
branches with different choices of step, order and monitor. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Retry Set AndersonAC.S78 AndersonAC.AgentS45

variable {P : Law} {d m D : ℕ} (W : Split P (rarity d))

theorem retry_selected (D : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    ∃ t > 0, ∀ g, 0 < g → g < t → ∀ m : ℕ, ∀ (J : Type) [Countable J]
    (n : J → ℕ) (A : J → Set (Sample d m)) (F : J → ℕ → Set (Sample d m)),
    (∀ i k, Branches W D H g (n i) (waiting (A i) (F i) k) (F i k)) →
    (∀ i k, (W.random (ranks capacity) _).real (waiting (A i) (F i) k) ≤
      (W.random (ranks capacity) _).real (A i) * birthBound (eta/4) (n i) ^ k) ∧
    ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m), ∀ i, ω ∈ A i →
      ω ∉ F i (selected (F i) ω) ∧ ∀ k < selected (F i) ω, ω ∈ F i k := by
  obtain ⟨u,hu,G⟩ := W.partitioned_bound D hH
  refine ⟨u,hu,?_⟩
  intro g hg hs m J _ n A F h
  have hb (i : J) (k : ℕ) :=
    G g hg hs (eta/4) (by linarith) m (n i) _ (ranks capacity) _ _ (h i k).cover
  refine ⟨fun i => Retry.tail (Real.exp_pos _).le (hb i),?_⟩
  rw [ae_all_iff]
  intro i
  have hp : birthBound (eta/4) (n i) < 1 :=
    Real.exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  filter_upwards [Retry.succeeds (Real.exp_pos _).le hp (hb i)] with ω hw
  exact fun ha => Retry.selected_good (F i) (hw ha)

end Anderson.Scheduling
