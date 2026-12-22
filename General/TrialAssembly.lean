module

public import General.TrialPlan

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Assemble a history on the physical experiment, without any further
probabilistic hypothesis on the collection of final certificates. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Filter AndersonAC AndersonAC.S78
open scoped ENNReal

variable {α : Type} [MeasurableSpace α] {d m : ℕ} {P : Law}
variable {W : Split P (rarity d)} {Q : Measure α} [IsProbabilityMeasure Q]
variable {g E a c Ch Clate : ℝ} {b : S9.CertificateBounds}

def TrialPlan.run (T : W.TrialPlan Q g E b Ch a c Clate m)
    (hg : 0 < g) (hr : W.Ready g) (hm : 4*startDepth g ≤ m) (ha : a ≤ tagExponent d)
    (hs : birthBound a (startDepth g) + birthBound a (startDepth g) ≤
      birthBound c (startDepth g + 1)) :
    Anderson.History.Run P d m (startDepth g) g E b Ch c Clate (Experiment α (Torus d m)) := by
  let cfg := W.trueConfig (α := α) d m
  let μ := W.random Q (Torus d m)
  let A := S9.trueCertificateEvent d m (g * P.R) E (height g m) b
  let S := {ω | Survives T.trace T.process T.late ω}
  have he : ∀ᵐ ω ∂μ, ω ∈ S → cfg ω ∈ A := by
    filter_upwards [W.terminal_inverses Q d m hg E, W.exact_matrix Q d m g, T.endpoint]
      with ω hi hmat hend hS
    change S9.matrixCertificate (OAI.Anderson.periodicHamiltonian (g * P.R)
      (W.trueConfig d m ω)) E (height g m) b
    rw [hmat]
    exact (hend hi hS).certificate hi
  refine {
    μ := μ
    prob := by unfold μ; infer_instance
    trueConfig := cfg
    trueConfig_measurable := (W.config_preserves Q d m).measurable
    law := (W.config_preserves Q d m).map_eq
    history := T.trace
    history_C := T.C
    pending_measurable := T.measurable
    birth_measurable := T.births
    slots := ⟨T.process,T.slot,T.inj,T.index,fun i =>
      W.conditional_estimate Q hr hm ha hs T.process i (T.estimates i)⟩
    birth_in_slot := T.birth_in
    late := T.late
    late_card := T.count
    late_scale := T.after
    exceptional := {ω | ¬ (ω ∈ S → cfg ω ∈ A)}
    exceptional_null := ae_iff.mp he
    success := S ∩ cfg ⁻¹' A
    failure_cover := ?_
    certificate := inter_subset_right
  }
  intro ω hf
  by_cases h : Survives T.trace T.process T.late ω
  · exact Or.inr fun hx => hf ⟨h,hx h⟩
  left
  unfold Survives at h
  by_cases hx : ∀ x, ω ∉ T.trace.pending (m / 2) x
  · have hh : ¬ (∀ i ∈ T.late, ω ∉ T.process.event i) := fun h' => h ⟨hx,h'⟩
    push Not at hh
    obtain ⟨i,hi,hw⟩ := hh
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,hw⟩)
  · push Not at hx
    exact Or.inl (mem_iUnion.mpr hx)

end Anderson.Split
