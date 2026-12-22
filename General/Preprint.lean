module

public import General.Complete
public import General.ConcreteProgramBorel

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Proposition 5 with the original real coordinates, positive hopping,
a threshold at most one half, common certificate constants across the
window and a volume threshold that may depend on the energy. -/
noncomputable section
namespace Anderson
open MeasureTheory Set OAI.Anderson AndersonAC

theorem raw_proposition_five {e₂ : ℝ} (he : e₂ ∈ Ioo (0:ℝ) (1/100)) :
    RawPropositionFive e₂ :=
  (numerical_trials he).raw

theorem raw_eventual_half {e₂ : ℝ} (he : e₂ ∈ Ioo (0:ℝ) (1/100)) :
    ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
      ∃ c ∈ Ioc (0:ℝ) (1/2), ∀ g : ℝ, 0 < g → g < c →
        ∃ b : S9.CertificateBounds, ∀ E ∈ energyWindow d e₂,
          ∃ m₀ : ℕ, ∀ m ≥ m₀, 1/2 ≤ Raw.probability true P d g E b m :=
  (raw_proposition_five he).half

/-- An alternative end-to-end route through the real-coordinate version. -/
theorem tup0035_via_raw : TUP0035 :=
  tup0035_of_propositionFive (e₂ := 1/200) (by norm_num)
    ((Raw.version_iff true _).mp (raw_proposition_five (by constructor <;> norm_num)))

end Anderson
