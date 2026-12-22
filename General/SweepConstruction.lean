module

public import General.PhysicalMonitor
public import General.Monitored

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The finite construction problem after the analytic trial estimates.
The slot assumptions specify the actual stopped sweeps and the structural
conditions of their history. The partial sums and local estimates follow
from the observable descriptions. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Filter AndersonAC AndersonAC.S78 Scales

namespace Split

variable {α : Type} [MeasurableSpace α] {d m : ℕ} {P : Law}
variable (W : Split P (rarity d)) (Q : Measure α) [IsProbabilityMeasure Q]

def Swept (D : ℕ) (C g : ℝ) (n : ℕ)
    (A F : Set (Experiment α (Torus d m))) : Prop :=
  Disjoint A F ∨ (0 < (W.random Q _).real A →
    ∃ j : ℕ, startDepth g ≤ j ∧ j ≤ m ∧ n ≤ j+1 ∧ W.PhysicalMonitor Q D C g j m A F)

def SweepSlot (D : ℕ) (C g : ℝ)
    (B : BirthProcess (Experiment α (Torus d m))) (i : ℕ) : Prop :=
  (∃ (j : Label d) (N : Set (Experiment α (Torus d m))),
    (startBox m g j).Nonempty ∧ B.scale i = startDepth g + 1 ∧
    B.event i ⊆ preTag m g j ∪ N ∧
    ∀ A, MeasurableSet[B.history i] A → Unseen (startBox m g j) A ∧
      W.Swept Q D C g (startDepth g) A N) ∨
  (∀ A, MeasurableSet[B.history i] A → W.Swept Q D C g (B.scale i) A (B.event i))

structure SweepPlan (D : ℕ) (H g E : ℝ) (b : S9.CertificateBounds) (Ch Clate : ℝ) (m : ℕ) where
  trace : PendingHistory d m (startDepth g) (Experiment α (Torus d m))
  C : trace.C = Ch
  measurable : ∀ j x, MeasurableSet (trace.pending j x)
  births : ∀ k, MeasurableSet (trace.birth k)
  process : BirthProcess (Experiment α (Torus d m))
  slot : BirthLabel (Torus d m) → ℕ
  inj : Function.Injective slot
  index : ∀ k, process.scale (slot k) = k.scale
  birth_in : ∀ k, trace.birth k ⊆ process.event (slot k)
  cover : ∀ i, W.SweepSlot Q D H g process i
  late : Finset ℕ
  count : (late.card : ℝ) ≤ Clate * ((m:ℝ)+1) * (4:ℝ)^(20*d*m)
  after : ∀ i ∈ late, m / 2 ≤ process.scale i
  endpoint : ∀ᵐ ω ∂W.random Q (Torus d m), S9.allPrincipalInvertible (W.physical d m g ω) E →
    Survives trace process late ω → EndpointControl (W.physical d m g ω) E (height g m) b

end Split

def SweepConstruction (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∀ W : Split P (Split.rarity d),
    ∃ (D : ℕ) (H Ch Clate t : ℝ), 1 ≤ H ∧ 1 ≤ Ch ∧ 0 ≤ Clate ∧ 0 < t ∧
    ∀ g : ℝ, 0 < g → g < t → ∃ b : S9.CertificateBounds,
      ∀ E ∈ OAI.Anderson.energyWindow d e₂, ∀ᶠ m : ℕ in atTop,
        ∃ (α : Type) (_ : MeasurableSpace α) (Q : Measure α), IsProbabilityMeasure Q ∧
          Nonempty (W.SweepPlan Q D H g E b Ch Clate m)


theorem SweepConstruction.monitored {e₂ : ℝ} (h : SweepConstruction e₂) :
    MonitoredTrials e₂ := by
  intro d hd P hm hv W
  obtain ⟨D,H,Ch,Clate,t,hH,hCh,hClate,ht,hsmall⟩ := h d hd P hm hv W
  obtain ⟨Z,hZ,u,hu,hbound⟩ := W.physical_monitor_cover hH
  refine ⟨D,16,Z,Ch,Clate,min t u,hH.trans hZ,hCh,hClate,lt_min ht hu,?_⟩
  intro g hg hg'
  obtain ⟨hgt,hgu⟩ := lt_min_iff.mp hg'
  obtain ⟨b,hb⟩ := hsmall g hg hgt
  refine ⟨b,fun E hE => ?_⟩
  filter_upwards [hb E hE] with m hx
  obtain ⟨α,mα,Q,hQ,⟨T⟩⟩ := hx
  letI : MeasurableSpace α := mα
  letI : IsProbabilityMeasure Q := hQ
  have hc {A F : Set (Split.Experiment α (Torus d m))} (ha : MeasurableSet A)
      {n : ℕ} (ht : W.Swept Q D H g n A F) : W.Covered Q D 16 Z g n A F := by
    rcases ht with hh | hh
    · exact Or.inl hh
    · refine Or.inr fun hp => ?_
      obtain ⟨j,hj,hjm,hn,hh'⟩ := hh hp
      exact ⟨j,hj,hjm,hn,hbound g hg hgu j m hj hjm α Q _ A F D ha hp hh'⟩
  have ha (i : ℕ) : W.SlotCover Q D 16 Z g T.process i := by
    rcases T.cover i with ⟨j,N,hj,he,hf,hx⟩ | hx
    · exact Or.inl ⟨j,N,hj,he,hf,fun A hA =>
        ⟨(hx A hA).1,hc (T.process.history.le i _ hA) (hx A hA).2⟩⟩
    · exact Or.inr (fun A hA => hc (T.process.history.le i _ hA) (hx A hA))
  exact ⟨α,mα,Q,hQ,⟨⟨T.trace,T.C,T.measurable,T.births,T.process,T.slot,T.inj,T.index,
    T.birth_in,ha,T.late,T.count,T.after,T.endpoint⟩⟩⟩

theorem SweepConstruction.propositionFive {e₂ : ℝ} (h : SweepConstruction e₂) :
    PropositionFive e₂ := h.monitored.propositionFive

theorem SweepConstruction.interval {e₂ : ℝ} (he : 0 < e₂) (h : SweepConstruction e₂) :
    IntervalClaim e₂ := h.monitored.numerical.interval he

theorem SweepConstruction.tup0035 {e₂ : ℝ} (he : 0 < e₂) (h : SweepConstruction e₂) :
    TUP0035 := h.monitored.tup0035 he

end Anderson
