module

public import General.Handled
public import General.PendingChoice
public import General.StageTrace

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A choice of ordinary increments and a finite list of clearing
decisions give the stage update. No persistence or cluster condition
is assumed. The deterministic clearing schedule is tested against
the snapshot taken immediately after the ordinary pass. -/
noncomputable section
namespace Anderson.Scheduling
open Split History Potential Scales AndersonAC.S78
open scoped Classical

variable {P : Law} {d m : ℕ} {g Ch : ℝ} (W : Split P (rarity d))
variable (B : BirthLabel (Torus d m) → Set (Sample d m)) (ω : Sample d m)
variable (j : ℕ) (s t : Potential (Torus d m))

def midway (g : ℝ) (s : Potential (Torus d m)) (j : ℕ)
    (lost : Finset (Torus d m)) (ξ : Torus d m → ℝ) :=
  (s.markPending lost s.V).advance g j m ξ

structure BatchStep (g Ch : ℝ) where
  lost : Finset (Torus d m)
  ξ : Torus d m → ℝ
  touched : Finset (Torus d m)
  birth : ∀ i ∈ lost, freshMark Ch B (j+1) i ω
  run : Batch W g ω.2 (j+1) (fun i => freshMark Ch B (j+1) i ω)
    (midway g s j lost ξ) t touched
  policy : clearingScheduled (j+1) m →
    let A := (midway g s j lost ξ).pending
    ∀ x ∈ A, x ∈ touched ↔ x ∈ Snapshot.small A (j+1)

namespace BatchStep
variable {W B ω j s t}
variable (b : BatchStep W B ω j s t g Ch)

def actual : Prop :=
  ∀ i ∈ s.live, i ∉ s.pending → i ∉ b.lost →
    b.ξ i = W.reveal.ordinary g (height g m) (j-startDepth g) (ω.2 i).2.2

theorem phase (h : b.actual) : Nonempty (Phase W g ω.2 j m s t) :=
  ⟨⟨b.lost,b.ξ,h,b.run.clear⟩⟩

include b in
theorem transition (hd : 1 ≤ d) (hc : 1 ≤ Ch) {i : Torus d m} (hp : i ∈ t.pending) :
    freshMark Ch B (j+1) i ω ∨
    (i ∈ s.pending ∧ (clearingScheduled (j+1) m →
      ∃ U : Finset (Torus d m), i ∈ U ∧ stageScale 1 (j+1) m ^ (-nu d) < (U.card : ℝ) ∧
        (∀ y ∈ U, y ∈ t.pending) ∧ (∀ y ∈ U,
          physicalDistance d m i y ≤ Ch * (4 : ℝ) ^ ((8 + nu d) * ((j+1:ℕ) : ℝ))))) := by
  obtain ⟨hkeep,hnew⟩ := b.run.pending
  rcases hnew i hp with h|h
  · have hh : i ∈ s.pending ∪ (b.lost ∩ s.live) := (Finset.mem_sdiff.mp h).1
    rcases Finset.mem_union.mp hh with hold|hlost
    · exact Or.inr ⟨hold,fun he =>
        Snapshot.large_untouched _ _ hd hc _ _ (b.policy he) hkeep h⟩
    · exact Or.inl (b.birth i (Finset.mem_inter.mp hlost).1)
  · exact Or.inl h

end BatchStep
end Anderson.Scheduling
