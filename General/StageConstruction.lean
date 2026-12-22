module

public import General.StagePlan

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Reduction to the finite stage construction on one explicitly
specified probability space. No estimates of failure probabilities
or global hypotheses on successful histories occur in the interface. -/
noncomputable section
namespace Anderson
open MeasureTheory Scales Scheduling Filter AndersonAC AndersonAC.AgentS45

def StageConstruction (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∀ W : Split P (Split.rarity d),
    ∃ H Ch t : ℝ, 1 ≤ H ∧ (d:ℝ) ≤ Ch ∧ 0 < t ∧
    ∀ g : ℝ, 0 < g → g < t → ∃ b : S9.CertificateBounds,
      ∀ E ∈ OAI.Anderson.energyWindow d e₂, ∀ᶠ m : ℕ in atTop,
        ∃ S : Stages W H Ch g m, Nonempty (Finish S E b)

theorem StageConstruction.numerical {e₂ : ℝ} (h : StageConstruction e₂) :
    NumericalTrials e₂ := by
  intro d hd P hm hv W
  obtain ⟨H,Ch,t,hH,hCh,ht,hsmall⟩ := h d hd P hm hv W
  obtain ⟨u,hu,G⟩ := estimates W hH
  let a := min (Split.tagExponent d) (eta/4)
  have he := eta_pos
  have ha : 0 < a := lt_min (div_pos (Split.nu_range (d := d) (by omega)).1 (by norm_num))
    (by positivity)
  have h₁ : 4*a ≤ eta := by linarith [show a ≤ eta/4 from min_le_right _ _]
  have h₂ : 4*(a/4) ≤ eta := by linarith
  have hc : 1 ≤ Ch := (show (1:ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega)).trans hCh
  refine ⟨Ch,a,a/4,3,min (min t u) ((4:ℝ)⁻¹^1),hc,by positivity,by linarith,
    min_le_left _ _,by norm_num,lt_min (lt_min ht hu) (by norm_num),?_⟩
  intro g hg hg'
  obtain ⟨hgt,hgn⟩ := lt_min_iff.mp hg'
  obtain ⟨hgt',hgu⟩ := lt_min_iff.mp hgt
  have hn := depth_growth 1 hg hgn.le
  have hs : g ≤ 1 := hgn.le.trans (by norm_num)
  obtain ⟨b,hb⟩ := hsmall g hg hgt'
  refine ⟨b,fun E hE => ?_⟩
  filter_upwards [hb E hE,eventually_ge_atTop (4*startDepth g)] with m hx hm'
  obtain ⟨S,⟨F⟩⟩ := hx
  have hh := G g hg hgu hs hn m hm' S.scores S.later S.link S.admissible S.jobs a (a/4) h₁ h₂
  exact ⟨Tape capacity,inferInstance,ranks capacity,inferInstance,
    ⟨S.trialPlan F (by omega) hCh hg hn hm' hh⟩⟩

theorem StageConstruction.propositionFive {e₂ : ℝ} (h : StageConstruction e₂) :
    PropositionFive e₂ := h.numerical.propositionFive

theorem StageConstruction.interval {e₂ : ℝ} (he : 0 < e₂) (h : StageConstruction e₂) :
    IntervalClaim e₂ := h.numerical.interval he

theorem StageConstruction.tup0035 {e₂ : ℝ} (he : 0 < e₂) (h : StageConstruction e₂) :
    TUP0035 := h.numerical.tup0035 he

end Anderson
