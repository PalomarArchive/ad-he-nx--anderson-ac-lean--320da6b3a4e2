module

public import General.ConcreteContinuationVisible

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Refining a piece by the observed footprint and decision gives a
piece at the next address. The information retained by this refinement
includes every earlier event and every earlier measurable potential. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Piece
open MeasureTheory Scales Split AndersonAC.S78
open scoped Classical

variable {P : Law} {d m j n : ℕ} {g : ℝ} (p : Piece d m j n g)
    (W : Split P (rarity d)) (F : Sites d m) (fail : Prop) (D : Set (Sample d m))
    (hD : MeasurableSet[info g (n+1) (liveAccess g j (p.live \ F) p.pending)] D)
    (hL : Nonempty ↥(clearLive p.live F fail))

def after : Piece d m j (n+1) g where
  live := clearLive p.live F fail
  pending := clearPending p.live p.pending F fail
  V ω := (clearStep W g ω (p.state ω) F fail).V
  domain := D
  inhabited := hL
  retained := by
    rw [clear_access]
    exact hD
  potential := by
    rw [clear_access]
    exact clear_values_known W F fail p

theorem after_state (ω : Sample d m) :
    (p.after W F fail D hD hL).state ω = clearStep W g ω (p.state ω) F fail := by
  change Potential.mk (clearLive p.live F fail) (clearPending p.live p.pending F fail)
    (clearStep W g ω (p.state ω) F fail).V = _
  rw [← show (clearStep W g ω (p.state ω) F fail).live = clearLive p.live F fail from
    clear_live W F fail ω (p.state ω),
    ← show (clearStep W g ω (p.state ω) F fail).pending =
      clearPending p.live p.pending F fail from clear_pending W F fail ω (p.state ω)]

theorem after_space :
    (p.after W F fail D hD hL).space = info g (n+1) (liveAccess g j (p.live \ F) p.pending) := by
  simp only [space,after,clear_access]

theorem after_le : p.space ≤ (p.after W F fail D hD hL).space := by
  rw [after_space]
  exact clear_known _ _ _ _ _ _

theorem after_remembers (hsub : D ⊆ p.domain) {J : Journal d m} (hp : p.remembers J)
    (he : ∀ ω ∈ D, ω ∈ J.event (decode d m n) ↔ fail) : (p.after W F fail D hD hL).remembers J := by
  intro l hl
  change MeasurableSet[(p.after W F fail D hD hL).space] (D ∩ J.event (decode d m l))
  have hd : MeasurableSet[(p.after W F fail D hD hL).space] D := (p.after W F fail D hD hL).retained
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | rfl
  · have hh := hd.inter (p.after_le W F fail D hD hL _ (hp l hlt))
    rw [← Set.inter_assoc,Set.inter_eq_self_of_subset_left hsub] at hh
    exact hh
  · by_cases hf : fail
    · rw [Set.inter_eq_self_of_subset_left (show D ⊆ J.event (decode d m l) from
        fun ω hω => (he ω hω).mpr hf)]
      exact hd
    · have he' : D ∩ J.event (decode d m l) = ∅ :=
        Set.eq_empty_of_forall_notMem (fun ω hω => hf ((he ω hω.1).mp hω.2))
      rw [he']
      exact @MeasurableSet.empty _ (p.after W F fail D hD hL).space

end Anderson.Scheduling.Schedule.Replay.Piece
