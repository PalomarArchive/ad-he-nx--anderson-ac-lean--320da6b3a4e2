module

public import General.ConcreteDecaySeries

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The intermediate active sets along a replayed clearing lane. These
are measurable, retain at least half the sites and admit the same terminal
metric as the completed wave, uniformly in the chronological prefix. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT
open scoped Classical

variable {P : Law} {d m j : ℕ} {g H : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (V : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

def snapshot (j : ℕ) (ω : Sample d m) : Sites d m :=
  (middle W V J R j ω (states W T V J R j ω)).pending

def current (j n : ℕ) (ω : Sample d m) : Sites d m :=
  during J R (j+1) ω (snapshot W T V J R j ω) (states W T V J R j ω).live n

theorem states_pending_live (hm : startDepth g ≤ m) (ω : Sample d m) (j : ℕ) :
    (states W T V J R j ω).pending ⊆ (states W T V J R j ω).live := by
  induction j with
  | zero => exact (first_tracks T ω W hm).subset
  | succ k ih =>
    by_cases h : startDepth g ≤ k
    · rw [states_next W T V J R h]
      change (masks (nextState W V J R k ω _)).2 ⊆ (masks (nextState W V J R k ω _)).1
      rw [masks_next]
      exact Finset.sdiff_subset_sdiff
        (Finset.union_subset (Finset.union_subset ih Finset.inter_subset_right)
          Finset.inter_subset_right) (Finset.Subset.refl _)
    · rw [states,ite_eq_right h]
      exact (first_tracks T ω W hm).subset

theorem snapshot_sub (hm : startDepth g ≤ m) (j : ℕ) (ω : Sample d m) :
    snapshot W T V J R j ω ⊆ (states W T V J R j ω).live :=
  Finset.union_subset (states_pending_live W T V J R hm ω j) Finset.inter_subset_right

theorem known_snapshot (hm : startDepth g ≤ m) (j : ℕ) :
    Known (snapshot W T V J R j) :=
  ((known_masks W T V J R hm j).pair (known_losses V J j)).apply
    (fun p => p.1.2 ∪ (p.2 ∩ p.1.1))

theorem known_current (hm : startDepth g ≤ m) (j n : ℕ) :
    Known (current W T V J R j n) :=
  known_during J R (j+1) ((known_masks W T V J R hm j).apply Prod.fst)
    (known_snapshot W T V J R hm j) n

theorem current_first (j : ℕ) (ω : Sample d m) :
    current W T V J R j 0 ω = (states W T V J R j ω).live :=
  during_first J R (j+1) ω _ _ (by omega)

theorem current_last (hj : startDepth g ≤ j) (ω : Sample d m) :
    current W T V J R j (atSite (j+1) 2 (0 : Torus d m)) ω =
      (states W T V J R (j+1) ω).live := by
  rw [current,during_last,states_next W T V J R hj,live_next]
  rfl

theorem current_mono (j : ℕ) (ω : Sample d m) {n n' : ℕ} (h : n ≤ n') :
    current W T V J R j n' ω ⊆ current W T V J R j n ω :=
  during_mono J R (j+1) ω _ _ (by omega) h

theorem current_sub (j n : ℕ) (ω : Sample d m) :
    current W T V J R j n ω ⊆ (states W T V J R j ω).live :=
  Finset.sdiff_subset

theorem live_mono (ω : Sample d m) (hj : startDepth g ≤ j) {k : ℕ} (hk : j ≤ k) :
    (states W T V J R k ω).live ⊆ (states W T V J R j ω).live := by
  induction k,hk using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k h ih =>
    rw [states_next W T V J R (hj.trans h),live_next]
    exact Finset.sdiff_subset.trans ih

theorem current_half (hd : 2 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hk : d ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (hj : startDepth g ≤ j) (hjm : j < m)
    (ω : Sample d m) (n : ℕ) :
    Fintype.card (Torus d m) ≤ 2 * (current W T V J R j n ω).card := by
  refine (live_half W T V J R hd hg hs hk hm ω).trans (Nat.mul_le_mul_left _
    (Finset.card_le_card ((live_mono W T V J R ω (by omega : startDepth g ≤ j+1) hjm).trans ?_)))
  rw [states_next W T V J R hj,live_next]
  intro x hx
  obtain ⟨hl,he⟩ := Finset.mem_sdiff.mp hx
  refine Finset.mem_sdiff.mpr ⟨hl,fun h => he ?_⟩
  obtain ⟨z,hz,hx⟩ := (mem_removed (j+1) _ _ _ _ (by omega) x).mp h
  exact (mem_removed (j+1) _ _ _ _ (by omega) x).mpr
    ⟨z,((prior J _ _ n z).mp hz).1,hx⟩

theorem current_metric (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hn : 2 ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (h : initial g m ≤ smallLevel)
    (ω : Sample d m) (hb : CountBound J R g ω) (hj : startDepth g ≤ j) (hjm : j < m)
    (n : ℕ) (u v : Torus d m) :
    slope (j+1) * physicalDistance d m u v - error (level g (j+1) m) ≤
      terminalDistance (nnGraph d m) (current W T V J R j n ω)ᶜ u v := by
  refine wave_metric j _ _ _ _ hd hg hs hn hj hjm h ?_
    (states_metric_strong W T V J R hd hg hs hn hm h ω hb hj hjm.le) u v
  intro z hz
  exact hb _ (by omega) hjm z ((prior J (j+1) ω n z).mp hz).1

end Anderson.Scheduling.Schedule.Replay.Metric
