module

public import General.EndToEnd
public import General.Depth

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The success statement in the coordinates and scale of Proposition 5. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Filter Topology OAI.Anderson AndersonAC
open scoped ENNReal

theorem height_comparable {g : ℝ} (hg : 0 < g) : S9.comparableHeights (height g) := by
  let u := g ^ 2 * (4 : ℝ) ^ startDepth g
  have hu : 0 < u := by unfold u; positivity
  exact ⟨fun _ => div_pos hu (by positivity), u, u, hu, hu,
    Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩

def certificateProbability (P : Law) (d : ℕ) (g E : ℝ) (b : S9.CertificateBounds)
    (m : ℕ) : ℝ :=
  letI : SiteLaw := P.boxed
  (boxTorusLaw d m).real (S9.trueCertificateEvent d m (g * P.R) E (height g m) b)

/-- A sufficient form of Proposition 5. Uniformity in energy of the *rate*
of convergence is unnecessary. The same bounds b work over the full interval. -/
def PropositionFive (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℝ, 0 < g → g < c →
      ∃ b : S9.CertificateBounds, ∀ E ∈ energyWindow d e₂,
        Tendsto (certificateProbability P d g E b) atTop (𝓝 1)

theorem PropositionFive.finiteCriterion {e₂ : ℝ} (h : PropositionFive e₂) : FiniteCriterion e₂ := by
  intro d hd P hm hv
  obtain ⟨c, hc, ht⟩ := h d hd P hm hv
  refine ⟨c, hc, fun g hg hgc => ?_⟩
  obtain ⟨b, hb⟩ := ht g hg hgc
  letI : SiteLaw := P.boxed
  refine ⟨b, height g, height_comparable hg, fun E hE => ?_⟩
  filter_upwards [(hb E hE).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with m hm
  have hr : (1:ℝ)/2 < certificateProbability P d g E b m := hm
  have hx := ENNReal.ofReal_le_ofReal hr.le
  unfold certificateProbability Measure.real at hx
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hx

theorem interval_of_propositionFive {e₂ : ℝ} (he : 0 < e₂) (h : PropositionFive e₂) :
    IntervalClaim e₂ := interval_of_finiteCriterion he h.finiteCriterion

theorem tup0035_of_propositionFive {e₂ : ℝ} (he : 0 < e₂) (h : PropositionFive e₂) :
    TUP0035 := (interval_of_propositionFive he h).tup0035

end Anderson
