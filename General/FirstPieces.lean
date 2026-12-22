module

public import General.Pieces

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Classify the output of the deletion pass by the live and pending
sets. Every coordinate of every stream is still available at entry. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set Function AndersonAC.S78 Recenter
open scoped Classical

variable {P : Law} {d m a : ℕ} {g H : ℝ} (T : ∀ i : Block d m g, PreScore i H)

theorem pending_known (i : Torus d m) :
    MeasurableSet[preliminary d m g] {ω | i ∈ (firstState T ω).pending} := by
  have hn : number (home g i) < Fintype.card (Block d m g) := (Fintype.equivFin _ _).isLt
  simp only [pending_iff,ofPred_mem_eq]
  exact (blocks d m g).mono hn _ (T (home g i)).rejected_known

theorem starting_pieces (hd : 1 ≤ d) (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m)
    (h : ∀ ω, Nonempty ↥(firstState T ω).live) (a : ℕ) :
    ∃ L : Pieces d m (startDepth g) a g, L.describes (firstState T) := by
  let K := {S : Sites d m // Nonempty ↥S} × Sites d m
  let D := fun k : K => {ω | (firstState T ω).live = k.1.val ∧ (firstState T ω).pending = k.2}
  have known (k : K) : MeasurableSet[preliminary d m g] (D k) := by
    let : MeasurableSpace (Sample d m) := preliminary d m g
    exact (known_finset (live_known T hm) k.1.val).inter (known_finset (pending_known T) k.2)
  let p : K → Piece d m (startDepth g) a g := fun k =>
    ⟨k.1.val,k.2,fun ω => (firstState T ω).V,D k,k.1.property,
      info.start hd hn hm _ _ (known k),(values_known T hm).mono (info.start hd hn hm _) le_rfl⟩
  have hs : Pairwise (Disjoint on D) := by
    intro k l hkl
    refine Set.disjoint_left.mpr fun ω hk hl => hkl ?_
    exact Prod.ext (Subtype.ext (hk.1.symm.trans hl.1)) (hk.2.symm.trans hl.2)
  have hc : ∀ ω, ∃ k, ω ∈ D k :=
    fun ω => ⟨(⟨_,h ω⟩,(firstState T ω).pending),rfl,rfl⟩
  refine ⟨{Key := K,cell := p,separate := hs,covers := hc},?_⟩
  intro k ω hx
  change ω ∈ D k at hx
  change firstState T ω = ⟨k.1.val,k.2,(firstState T ω).V⟩
  rw [← hx.1,← hx.2]

theorem initial_pieces (hd : 2 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hk : d ≤ startDepth g)
    (hm : 4 * startDepth g ≤ m) (W : Split P (rarity d)) (U : Anchors d m g)
    (J : Journal d m) (R : Record d m) (hj : ∀ l < a, J.event (decode d m l) = ∅) :
    ∃ L : Pieces d m (startDepth g) a g, L.describes (states W T U J R (startDepth g)) ∧
      L.remembers J := by
  have he (ω : Sample d m) : Nonempty ↥(firstState T ω).live := by
    rw [← states_first W T U J R]
    exact nonempty_state W T U J R hd hg hs hk hm le_rfl (by omega) ω
  obtain ⟨L,hL⟩ := starting_pieces T (by omega) (by omega) (by omega) he a
  refine ⟨L,?_,?_⟩
  · intro k ω hw
    rw [states_first]
    exact hL _ _ hw
  · intro k l hl
    rw [hj l hl,inter_empty]
    exact @MeasurableSet.empty _ (L.cell k).space

end Anderson.Scheduling.Schedule.Replay
