module

public import General.PreBirth
public import General.Terminal
public import General.History

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Local conditions on an ordered set of numerical trials. The initial
tag tests, the true-field law, simultaneous invertibility, terminal
reconstruction and history estimates are discharged by the project. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Filter AndersonAC AndersonAC.S78
open scoped ENNReal

variable {α : Type} [MeasurableSpace α] {d m : ℕ} {P : Law}
variable (W : Split P (rarity d)) (Q : Measure α) [IsProbabilityMeasure Q]

/-- At each preliminary slot one may omit the tag failure from the
numerical estimate. The second branch covers the later trials. -/
def LocalEstimate (g a c : ℝ) (B : BirthProcess (Experiment α (Torus d m))) (i : ℕ) : Prop :=
  (∃ (j : Label d) (N : Set (Experiment α (Torus d m))),
    (startBox m g j).Nonempty ∧ B.scale i = startDepth g + 1 ∧
    B.event i ⊆ preTag m g j ∪ N ∧
    ∀ A, MeasurableSet[B.history i] A → Unseen (startBox m g j) A ∧
      (W.random Q _).real (A ∩ N) ≤ (W.random Q _).real A * birthBound a (startDepth g)) ∨
  (∀ A, MeasurableSet[B.history i] A →
      (W.random Q _).real (A ∩ B.event i) ≤ (W.random Q _).real A * birthBound c (B.scale i))

theorem conditional_estimate {g a c : ℝ} (hr : W.Ready g) (hm : 4*startDepth g ≤ m)
    (ha : a ≤ tagExponent d)
    (hs : birthBound a (startDepth g) + birthBound a (startDepth g) ≤
      birthBound c (startDepth g + 1))
    (B : BirthProcess (Experiment α (Torus d m))) (i : ℕ)
    (hl : W.LocalEstimate Q g a c B i) :
    ∀ᵐ ω ∂W.random Q _, (W.random Q _)[(B.event i).indicator (fun _ => (1 : ℝ)) | B.history i] ω ≤
      birthBound c (B.scale i) := by
  apply conditional_bound _ (B.history.le i) (B.history.le (i+1) _ (B.adapted i))
  intro A hA
  rcases hl with ⟨j,N,hj,he,hF,h⟩ | h
  · rw [he]
    exact W.preSlot_bound Q hr hm hj (B.history.le i _ hA) (h A hA).1 hF ha hs (h A hA).2
  · exact h A hA

def Survives {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (H : PendingHistory d m n Ω)
    (B : BirthProcess Ω) (late : Finset ℕ) (ω : Ω) : Prop :=
  (∀ x, ω ∉ H.pending (m / 2) x) ∧ (∀ j ∈ late, ω ∉ B.event j)

/-- Remaining finite numerical data. No probability threshold on successful
histories is part of this structure. The bound for each slot must hold
on every retained event, including histories of earlier failures. -/
structure TrialPlan (g E : ℝ) (b : S9.CertificateBounds) (Ch a c Clate : ℝ) (m : ℕ) where
  trace : PendingHistory d m (startDepth g) (Experiment α (Torus d m))
  C : trace.C = Ch
  measurable : ∀ j x, MeasurableSet (trace.pending j x)
  births : ∀ k, MeasurableSet (trace.birth k)
  process : BirthProcess (Experiment α (Torus d m))
  slot : BirthLabel (Torus d m) → ℕ
  inj : Function.Injective slot
  index : ∀ k, process.scale (slot k) = k.scale
  birth_in : ∀ k, trace.birth k ⊆ process.event (slot k)
  estimates : ∀ i, W.LocalEstimate Q g a c process i
  late : Finset ℕ
  count : (late.card : ℝ) ≤ Clate * ((m:ℝ)+1) * (4:ℝ)^(20*d*m)
  after : ∀ i ∈ late, m / 2 ≤ process.scale i
  endpoint : ∀ᵐ ω ∂W.random Q (Torus d m), S9.allPrincipalInvertible (W.physical d m g ω) E →
    Survives trace process late ω → EndpointControl (W.physical d m g ω) E (height g m) b

end Anderson.Split
