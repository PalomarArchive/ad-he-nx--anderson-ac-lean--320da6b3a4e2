module

public import General.ConcreteTraceKeeps
public import General.Construction

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Writing a single measurable heat trial at its representative.
The numerical trial uses only earlier observations. Its admissibility
persists for any script extending this decision. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Script
open MeasureTheory Scales Split AndersonAC S78
open scoped Classical

variable {P : Law} {d m j a : ℕ} {S g E cP C : ℝ} {X Y : Script d m g} {z : Torus d m}
  {D : Trials d m (level g (j+1) m)}

def writeTrial (X : Script d m g) (j : ℕ) (z : Torus d m) (D : Trials d m (level g (j+1) m)) :
    Script d m g where
  J := X.write (atSite (j+1) 1 z) (fun _ => D.failure) (fun _ => D.failure_measurable)
  D := Function.update X.D (j+1) (Function.update (X.D (j+1)) z D)
  replaceAt := X.replaceAt

theorem writeTrial_keeps (X : Script d m g) (j : ℕ) (z : Torus d m)
    (D : Trials d m (level g (j+1) m)) :
    X.Keeps (X.writeTrial j z D) (atSite (j+1) 1 z) := by
  refine ⟨fun _ hi => write_before (X := X) (fun _ => D.failure)
    (fun _ => D.failure_measurable) hi,?_,fun _ _ => rfl⟩
  intro l y hl
  dsimp only [writeTrial]
  by_cases he : l = j+1
  · subst l
    have hn : y ≠ z := by intro h; exact (lt_irrefl _) (h ▸ hl)
    rw [Function.update_self,Function.update_of_ne hn]
  · rw [Function.update_of_ne he]

theorem trial_written (h : (X.writeTrial j z D).Keeps Y a)
    (ha : atSite (j+1) 1 z < a) :
    Y.J.event ((j+1,1),z) = D.failure ∧ Y.D (j+1) z = D := by
  rw [h.flag (j+1) 1 z ha,h.trials _ _ ha]
  constructor
  · have hh := write_after (X := X) (a := atSite (j+1) 1 z)
      (fun _ => D.failure) (fun _ => D.failure_measurable) le_rfl
    simp only [atSite,Equiv.apply_symm_apply] at hh
    exact hh
  · simp [writeTrial]

variable (W : Split P (rarity d)) (T : ∀ i : Block d m g, PreScore i S)
  (U : Anchors d m g)

def Entries (X : Script d m g) (j : ℕ) (z : Torus d m) (D : Trials d m (level g (j+1) m))
    (c K : ℝ) (qlag : ℝ → ℝ) : Prop :=
  ∀ k, 0 < (W.random (ranks capacity) _).real (D.domain k) →
    TrialEntry W T U X.J X.R (D.q k) (D.domain k) (atSite (j+1) 1 z) z c K ∧
    HeatStart (level g (j+1) m) qlag (D.r k) (D.G k)

variable {W T U} {c K : ℝ} {qlag : ℝ → ℝ}

theorem Entries.extend (h : Entries W T U X j z D c K qlag)
    (hk : X.Keeps Y (atSite (j+1) 1 z)) : Entries W T U Y j z D c K qlag := by
  have h₀ : laneEnd d m (j+1) 0 ≤ atSite (j+1) 1 z := by
    rw [(lane_succ _).1]
    exact (lane_bounds _ _ z).1
  have h₁ := (beforeOrdinary j).trans ((lane_le _ _).trans h₀)
  intro k hp
  obtain ⟨he,hs⟩ := h k hp
  refine ⟨⟨he.start,?_,he.queries,he.values,he.bounded,he.visible,?_⟩,hs⟩
  · obtain ⟨ω,M,F,A,A',hmem,hA,hp,hf,hh⟩ := he.witness
    refine ⟨ω,M,F,A,A',hmem,?_,?_,hf,hh⟩
    · change A = (interim W T U Y j ω).pending
      rw [hk.same_interim W T U h₀]
      exact hA
    · rw [show states W T U Y.J Y.R j = states W T U X.J X.R j from hk.same_play W T U h₁]
      exact hp
  · intro l hl
    rw [hk.events l hl]
    exact he.earlier l hl

theorem Entries.valid (p : Parameters W T U)
    (h : Entries W T U X j z D p.c p.K p.qlag)
    (hj : startDepth g ≤ j) (hj' : 2*(j+1) ≤ m)
    (he : (X.writeTrial j z D).Keeps Y a) (ha : atSite (j+1) 1 z < a) :
    p.valid Y (atSite (j+1) 1 z) := by
  obtain ⟨hevent,hd⟩ := trial_written he ha
  have hentry := h.extend ((X.writeTrial_keeps j z D).chain he ha.le)
  refine Or.inr ⟨j,z,Equiv.apply_symm_apply _ _,hj,hj',hevent.trans (congrArg Trials.failure hd.symm),?_⟩
  rw [hd]
  exact hentry

end Anderson.Scheduling.Schedule.Replay.Script
