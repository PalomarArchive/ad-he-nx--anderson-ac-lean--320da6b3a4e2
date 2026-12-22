module

public import General.Construction

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Composition of the preliminary, ordinary and final jobs. The only
step of this induction using a clearing procedure is the existential
extension between the end of one ordinary lane and the start of the next. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Parameters
open MeasureTheory Scales Split Set Function AndersonAC.S78 Script
open scoped Classical
set_option maxHeartbeats 2000000

variable {P : Law} {d m j a b : ℕ} {g S : ℝ} {W : Split P (rarity d)}
variable {U : Anchors d m g} {T : ∀ i : Block d m g, PreScore i S} {p : Parameters W T U}

theorem Built.advance (h : p.Built j (laneStart d m (j+1) 0))
    (hj : startDepth g ≤ j) (hjm : j < m) (hc : p.ClearingStep j) :
    p.Built (j+1) (laneEnd d m (j+1) 1) := by
  obtain ⟨X,L,hL,hJ,hprev⟩ := h
  obtain ⟨D,hD⟩ := Lane.normal_exists W U p.E L p.large hj hjm.le p.room
    (p.cover j hj hjm.le) p.retry
  let V := X.ordinaryLane D
  have he : X.Keeps V (laneStart d m (j+1) 0) := X.ordinary_keeps D
  have h₀ := beforeOrdinary (d := d) (m := m) j
  have hLV : L.describes (play W T U V j) := by
    rw [he.same_play W T U h₀]
    exact hL
  obtain ⟨hw,hr⟩ := ordinary_written (X := X) (D := D) (Keeps.refl V _)
  have step :
      ∃ M : Pieces d m (j+1) (laneStart d m (j+1) 1) g,
        M.describes (interim W T U V j) ∧ M.remembers V.J ∧
        Lane.carries M (play W T U V j) :=
    hD.exit_partition hw (he.remembers hJ) hr hLV
  obtain ⟨M,hd,hm,ho⟩ := step
  obtain ⟨Z,N,hVZ,hN,hZ,hclear⟩ := hc hj hjm V M hd hm ho
  refine ⟨Z,N,hN,hZ,?_⟩
  intro Y hZY
  have hVY : V.Keeps Y (laneEnd d m (j+1) 0) := by
    rw [(lane_succ _).1]
    exact hVZ.chain hZY (lane_le _ _)
  have hXY := he.chain hVY (lane_le _ _)
  obtain ⟨hvalid,hpast⟩ := hprev Y hXY
  obtain ⟨hcell,hlink⟩ := hclear Y hZY
  obtain ⟨hw',hr'⟩ := ordinary_written (X := X) (D := D) hVY
  refine ⟨?_,?_⟩
  · intro l hl
    by_cases hpre : l < laneStart d m (j+1) 0
    · exact hvalid l hpre
    by_cases hend : l < laneEnd d m (j+1) 0
    · exact Or.inl (hw'.cells (hXY.remembers hJ) (by linarith [p.hd]) (by linarith [p.hk,p.hd])
        (by linarith [p.hm]) l (le_of_not_gt hpre) hend)
    · apply hcell l _ hl
      rw [← (lane_succ _).1]
      exact le_of_not_gt hend
  · intro k hk hkj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hkj) with rfl|hlt
    · refine ⟨?_,fun _ _ => hlink⟩
      have hLY : L.describes (play W T U Y k) := by
        rw [hXY.same_play W T U h₀]
        exact hL
      exact hD.installed hw' hr' p.hg p.hs p.large p.lower hLY
    · exact hpast k hk hlt

theorem all_stages (p : Parameters W T U)
    (hc : ∀ j, startDepth g ≤ j → j < m → p.ClearingStep j) :
    p.Built m (laneEnd d m m 1) := by
  have h (j : ℕ) (hj : startDepth g ≤ j) (hm : j ≤ m) :
      p.Built j (laneEnd d m j 1) := by
    induction j,hj using Nat.le_induction with
    | base => exact p.start _
    | succ k h₁ ih =>
      have h₂ : k < m := hm
      exact ((ih h₂.le).pad le_rfl (beforeOrdinary _)).advance h₁ h₂ (hc k h₁ h₂)
  exact h m (by linarith [p.hm]) le_rfl

theorem tickets (p : Parameters W T U)
    (hc : ∀ j, startDepth g ≤ j → j < m → p.ClearingStep j) :
    Tickets W T U p.E p.cP p.CP p.cL p.CL p.C₀ p.C p.H p.c p.K p.qlag p.hd p.hg p.hk p.hm := by
  have hb := p.all_stages hc
  rw [(lane_succ _).2.1] at hb
  obtain ⟨X,L,hL,hJ,hprev⟩ := hb
  have hm : startDepth g ≤ m := by linarith [p.hm]
  obtain ⟨D,hD⟩ := Lane.last_exists W U p.E L p.large hm p.room
    (p.cover m hm le_rfl) p.retry
  let V := X.finalLane D
  let Y := V.blank (laneEnd d m m 2)
  have hv : V.Keeps Y (laneEnd d m m 2) := V.blank_keeps _
  have he : X.Keeps Y (laneStart d m m 2) :=
    (X.finalLane_keeps D).chain hv (lane_le _ _)
  have hw : D.written Y.J :=
    fun l h₁ h₂ => (hv.events l h₂).trans (X.finalLane_written D l h₁ h₂)
  have hLY : L.describes (play W T U Y m) := by
    rw [he.same_play W T U (lane_succ m).2.1.le]
    exact hL
  obtain ⟨hvalid,hpast⟩ := hprev Y he
  refine ⟨Y.J,Y.D,Y.replaceAt,?_,?_,?_,?_⟩
  · intro l
    by_cases h₁ : l < laneStart d m m 2
    · exact hvalid l h₁
    by_cases h₂ : l < laneEnd d m m 2
    · exact Or.inl (hw.cells (he.remembers hJ) (by linarith [p.hd]) (by linarith [p.hk,p.hd])
        hm l (le_of_not_gt h₁) h₂)
    · refine Or.inl (Y.J.empty_cells W l ?_)
      exact write_after (X := V) (fun _ => ∅) (fun _ => MeasurableSet.empty) (le_of_not_gt h₂)
  · exact hD.finalCommit hLY hw p.hd p.hg p.hk p.hm p.large p.lower
  · exact ae_of_all _ (fun ω j hj hjm => (hpast j hj hjm).1 ω)
  · exact fun j hj hjm => (hpast j hj hjm).2 hj hjm

end Anderson.Scheduling.Schedule.Replay.Parameters
