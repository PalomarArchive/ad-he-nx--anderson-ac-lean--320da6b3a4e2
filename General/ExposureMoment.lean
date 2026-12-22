module

public import General.NormalizedInput
public import General.SelectedSlots

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Witnesses refer to the scalar at the chosen site on this subevent.
The slot scalar can be a completely different function off that set. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Seeds Sharp AndersonAC.S45 Set
open scoped ENNReal

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι] [Fintype ι]
variable {P : Law} {p : ℝ} (W : Split P p) (Q : Measure α) [IsProbabilityMeasure Q]

theorem change_on_event {A : Set (Experiment α ι)} (hA : MeasurableSet A)
    {f ξ : Experiment α ι → ℝ} {v B : ℝ} (hξ : Measurable ξ)
    (he : EqOn ξ f A) (hf : MomentLaw (W.conditioned Q A) v B f) :
    MomentLaw (W.conditioned Q A) v B ξ := by
  have hh : ξ =ᵐ[W.conditioned Q A] f := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem (μ := W.random Q ι) hA] with ω hw
    exact he hw
  refine ⟨hξ,(integral_congr_ae hh).trans hf.mean,?_,?_⟩
  · exact (integral_congr_ae (hh.pow_const 2)).trans hf.variance
  · filter_upwards [hh,hf.bounded] with ω he' hb
    rwa [he']

/-- The mask permits exactly one exposure. A tagged mark may be queried
only on the initial sweep. A complete clearing is restricted to early
stages. The terminal sweep occurs at depth m. -/
inductive Exposure (g : ℝ) (m : ℕ) (A : Set (Experiment α ι)) (ξ : Experiment α ι → ℝ) :
    ℕ → ℝ → Prop where
  | tagged (i : ι) (h : Hidden i A) (e : EqOn ξ (fun ω => g * mark i ω) A) :
      Exposure g m A ξ (startDepth g) (g^2)
  | ordinary (i : ι) (j : ℕ) (h : Before i (j-startDepth g) A)
      (e : EqOn ξ (fun ω => W.reveal.ordinary g (height g m) (j-startDepth g) (seeds i ω)) A) :
      Exposure g m A ξ j (level g j m)
  | clearing (i : ι) (j : ℕ) (hj : 2*j ≤ m) (h : Before i (j-startDepth g) A)
      (e : EqOn ξ (fun ω => W.reveal.clearing g (j-startDepth g) (seeds i ω)) A) :
      Exposure g m A ξ j (Scales.residual g (j-startDepth g))
  | last (i : ι) (h : Before i (m-startDepth g) A)
      (e : EqOn ξ (fun ω => W.last g (m-startDepth g) (seeds i ω)) A) :
      Exposure g m A ξ m (2*height g m)

variable {W}

theorem Exposure.moment {A : Set (Experiment α ι)} {ξ : Experiment α ι → ℝ}
    {g v : ℝ} {j m : ℕ} (h : W.Exposure g m A ξ j v)
    (hg : 0 < g) (hs : g ≤ 1/2) (hj : startDepth g ≤ j) (hm : j ≤ m)
    (ht : level g j m ≤ 1) (hA : MeasurableSet A) (hp : 0 < (W.random Q ι).real A)
    (hξ : Measurable ξ) :
    MomentLaw (W.conditioned Q A) v (W.inputConstant * logFactor (level g j m)^2) ξ := by
  have hn := hj.trans hm
  have hη : 0 ≤ height g m := by unfold height; positivity
  have he : height g m ≤ Scales.residual g (j-startDepth g) := by
    rw [height_eq hn]
    exact residual_antitone g (Nat.sub_le_sub_right hm _)
  cases h with
  | tagged i ha e =>
    rw [level_start] at ht ⊢
    exact W.change_on_event Q hA hξ e (W.mark_moment Q ha hp hg hn ht)
  | ordinary i j ha e =>
    exact W.change_on_event Q hA hξ e
      (normalize_fixed W.loss_once (W.selected_ordinary Q hp ha hg hs hη he))
  | clearing i j _ ha e =>
    exact W.change_on_event Q hA hξ e (W.clear_moment Q ha hp hg hs hη he)
  | last i ha e =>
    have hh : level g j j = 2*height g j := by
      rw [level,← height_eq hn,two_mul]
    rw [hh]
    exact W.change_on_event Q hA hξ e (normalize_fixed W.loss_once (W.selected_last Q hg hs hn hp ha))

end Anderson.Split
