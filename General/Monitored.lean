module

public import General.LocalCover
public import General.Numerical
public import General.SlotCover

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! No probabilistic bound on an individual failure is a field of this
plan. Each retained event has an ordered raw monitor covering the
numerical failure. The exponents and the small-coupling thresholds
are chosen before volume, energy, auxiliary space or history. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Filter AndersonAC AndersonAC.S78 AndersonAC.AgentS45

namespace Split

variable {α : Type} [MeasurableSpace α] {d : ℕ} {P : Law}
variable (W : Split P (rarity d)) (Q : Measure α) [IsProbabilityMeasure Q]

structure MonitoredPlan (D k : ℕ) (H g E : ℝ) (b : S9.CertificateBounds) (Ch Clate : ℝ) (m : ℕ) where
  trace : PendingHistory d m (startDepth g) (Experiment α (Torus d m))
  C : trace.C = Ch
  measurable : ∀ j x, MeasurableSet (trace.pending j x)
  births : ∀ k, MeasurableSet (trace.birth k)
  process : BirthProcess (Experiment α (Torus d m))
  slot : BirthLabel (Torus d m) → ℕ
  inj : Function.Injective slot
  index : ∀ k, process.scale (slot k) = k.scale
  birth_in : ∀ k, trace.birth k ⊆ process.event (slot k)
  cover : ∀ i, W.SlotCover Q D k H g process i
  late : Finset ℕ
  count : (late.card : ℝ) ≤ Clate * ((m:ℝ)+1) * (4:ℝ)^(20*d*m)
  after : ∀ i ∈ late, m / 2 ≤ process.scale i
  endpoint : ∀ᵐ ω ∂W.random Q (Torus d m), S9.allPrincipalInvertible (W.physical d m g ω) E →
    Survives trace process late ω → EndpointControl (W.physical d m g ω) E (height g m) b

end Split

def MonitoredTrials (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∀ W : Split P (Split.rarity d),
    ∃ (D k : ℕ) (H Ch Clate t : ℝ), 1 ≤ H ∧ 1 ≤ Ch ∧ 0 ≤ Clate ∧ 0 < t ∧
    ∀ g : ℝ, 0 < g → g < t → ∃ b : S9.CertificateBounds,
      ∀ E ∈ OAI.Anderson.energyWindow d e₂, ∀ᶠ m : ℕ in atTop,
        ∃ (α : Type) (_ : MeasurableSpace α) (Q : Measure α), IsProbabilityMeasure Q ∧
          Nonempty (W.MonitoredPlan Q D k H g E b Ch Clate m)

theorem MonitoredTrials.numerical {e₂ : ℝ} (h : MonitoredTrials e₂) : NumericalTrials e₂ := by
  intro d hd P hm hv W
  obtain ⟨D,k,H,Ch,Clate,t,hH,hCh,hClate,ht,hsmall⟩ := h d hd P hm hv W
  obtain ⟨u,hu,hbound⟩ := Split.local_of_cover D k hH
  let a := min (Split.tagExponent d) (eta/4)
  have he := eta_pos
  have ha : 0 < a := lt_min (div_pos (Split.nu_range (d := d) (by omega)).1 (by norm_num))
    (by positivity)
  have h₁ : 4*a ≤ eta := by linarith [show a ≤ eta/4 from min_le_right _ _]
  have h₂ : 4*(a/4) ≤ eta := by linarith
  refine ⟨Ch,a,a/4,Clate,min t u,hCh,by positivity,by linarith,min_le_left _ _,
    hClate,lt_min ht hu,?_⟩
  intro g hg hg'
  obtain ⟨hgt,hgu⟩ := lt_min_iff.mp hg'
  obtain ⟨b,hb⟩ := hsmall g hg hgt
  refine ⟨b,fun E hE => ?_⟩
  filter_upwards [hb E hE] with m hx
  obtain ⟨α,mα,Q,hQ,⟨T⟩⟩ := hx
  letI : MeasurableSpace α := mα
  letI : IsProbabilityMeasure Q := hQ
  exact ⟨α,mα,Q,hQ,⟨⟨T.trace,T.C,T.measurable,T.births,T.process,T.slot,T.inj,T.index,
    T.birth_in,fun i => hbound g hg hgu d m P W α Q T.process i (T.cover i) a (a/4) h₁ h₂,
    T.late,T.count,T.after,T.endpoint⟩⟩⟩

theorem MonitoredTrials.propositionFive {e₂ : ℝ} (h : MonitoredTrials e₂) : PropositionFive e₂ :=
  h.numerical.propositionFive

theorem MonitoredTrials.tup0035 {e₂ : ℝ} (he : 0 < e₂) (h : MonitoredTrials e₂) : TUP0035 :=
  h.numerical.tup0035 he

end Anderson
