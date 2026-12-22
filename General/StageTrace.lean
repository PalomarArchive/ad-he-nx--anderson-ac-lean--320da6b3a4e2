module

public import General.BranchCover
public import General.Phases
public import General.LateLabels

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A snapshot is taken at the end of each ordinary-and-clearing stage.
The preliminary decisions enter the first snapshot, so no additional
birth scale is used. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History

variable {P : Law} {d m : ℕ} {H g Ch : ℝ} (W : Split P (rarity d))
abbrev States (d m : ℕ) := ℕ → Sample d m → Potential (Torus d m)

def snapshot (S : States d m) (g : ℝ) (j : ℕ) (x : Torus d m) : Set (Sample d m) :=
  {ω | startDepth g < j ∧ j ≤ m ∧ x ∈ (S j ω).pending}

structure Stages (H Ch g : ℝ) (m : ℕ) where
  scores : ∀ j : Block d m g, PreScore j H
  admissible : ∀ j, (scores j).Admissible
  anchors : Anchors d m g
  later : BirthProcess (Sample d m)
  link : blocks d m g (count d m g) ≤ later.history 0
  jobs : Jobs W H g later
  index : BirthLabel (Torus d m) ↪ ℕ
  scale : ∀ a, later.scale (index a) = a.scale
  states : States d m
  first : ∀ ω, states (startDepth g) ω = firstState scores ω
  visible : ∀ j x, MeasurableSet {ω | x ∈ (states j ω).pending}
  phases : ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∀ j, startDepth g ≤ j → j < m →
      Nonempty (Potential.Phase W g ω.2 j m (states j ω) (states (j+1) ω))
  transition : ∀ j, startDepth g ≤ j → j < m → ∀ x ω, x ∈ (states (j+1) ω).pending →
    freshMark Ch (occurrence anchors scores later link index) (j+1) x ω ∨
    (x ∈ (states j ω).pending ∧
      (startDepth g < j → clearingScheduled (j+1) m → cluster Ch (snapshot states g) (j+1) x ω))

namespace Stages
variable {W} (S : Stages (d := d) W H Ch g m)

def process := joined S.scores S.later S.link
def slot := place S.anchors S.index
def birth := occurrence S.anchors S.scores S.later S.link S.index

def marks (hd : 1 ≤ d) (hm : 0 < m) (hC : (d:ℝ) ≤ Ch) :
    Marks d m (startDepth g) (Sample d m) where
  pending := snapshot S.states g
  birth := S.birth
  C := Ch
  empty := by
    intro j hj x
    ext ω
    simp [snapshot,not_lt.mpr hj]
  step := by
    intro j hj x ω h
    obtain ⟨hn,hm',hp⟩ := h
    rcases S.transition j hj hm' x ω hp with hf | ⟨hb,hk⟩
    · exact Or.inl hf
    rcases eq_or_lt_of_le hj with he | hl
    · subst j
      rw [S.first] at hb
      exact Or.inl (first_birth S.anchors S.scores S.later S.link S.index hd hm hC hb)
    · exact Or.inr ⟨⟨hl,by omega,hb⟩,hk hl⟩

theorem snapshot_measurable (j : ℕ) (x : Torus d m) :
    MeasurableSet (snapshot S.states g j x) := by
  by_cases hj : startDepth g < j
  · by_cases hm : j ≤ m
    · simpa only [snapshot,hj,hm,true_and] using S.visible j x
    · simp [snapshot,hm]
  · simp [snapshot,hj]

theorem tracks (hg : 0 < g) (hm : startDepth g ≤ m) :
    ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
      Potential.Tracks W g ω.2 m (S.states m ω) := by
  filter_upwards [S.phases] with ω hw
  exact tracked_history W S.scores ω hg hm (fun j => S.states j ω) (S.first ω) hw m hm le_rfl

end Stages
end Anderson.Scheduling
