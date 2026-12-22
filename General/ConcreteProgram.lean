module

public import General.ConcreteProgramReplay
public import General.Program

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The finite combinatorial part of a continuation. A journal carries
the failure events. The record carries only retry values and the
inspected sites of each clearing. Neither measurability of snapshots
nor an independent estimate on the number of survivors is assumed.
The remaining work for an application is to give the journal and
record, verify the numerical witnesses for its nonempty branches and
control the final matrix on the surviving sites. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History Potential
open scoped Classical
set_option maxHeartbeats 1500000

section Known
variable {Ω α β : Type} [MeasurableSpace Ω]

/-- A finite data item whose fibres are measurable. -/
def Known (f : Ω → α) := ∀ a, MeasurableSet {ω | f ω = a}

theorem Known.pair {f : Ω → α} {g : Ω → β} (hf : Known f) (hg : Known g) :
    Known (fun ω => (f ω,g ω)) := by
  rintro ⟨a,b⟩
  simpa only [Prod.mk.injEq,Set.ofPred_and] using (hf a).inter (hg b)

theorem Known.test [Finite α] {f : Ω → α} (hf : Known f) (p : α → Prop) :
    MeasurableSet {ω | p (f ω)} := by
  have he : {ω | p (f ω)} = ⋃ a : {x // p x}, {ω | f ω = a.val} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun h => ⟨⟨f ω,h⟩,rfl⟩,fun ⟨a,h⟩ => h.symm ▸ a.property⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => hf _

theorem Known.apply [Finite α] {f : Ω → α} (hf : Known f) (g : α → β) :
    Known (fun ω => g (f ω)) := fun b => hf.test (fun x => g x = b)

theorem known_finset [Finite α] {f : Ω → Finset α}
    (h : ∀ i, MeasurableSet {ω | i ∈ f ω}) : Known f := by
  intro A
  have he : {ω | f ω = A} = ⋂ i, {ω | i ∈ f ω ↔ i ∈ A} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iInter,Finset.ext_iff]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ A
  · simpa only [hi,iff_true] using h i
  · simp only [hi,iff_false]; exact (h i).compl

theorem known_pi [Finite α] {f : Ω → α → β} (h : ∀ i, Known (fun ω => f ω i)) :
    Known f := by
  intro a
  have he : {ω | f ω = a} = ⋂ i, {ω | f ω i = a i} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iInter,funext_iff]
  rw [he]
  exact MeasurableSet.iInter fun i => h i _

end Known

variable {P : Law} {d m : ℕ} {g H Ch : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (U : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

theorem known_inspections (j : ℕ) : Known (R.inspect j) :=
  known_pi fun x => known_finset fun y => R.read j x y

theorem known_bad (j : ℕ) : Known (bad J j) := by
  refine known_finset fun x => ?_
  simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and,Set.ofPred_mem_eq]
  exact J.known _

theorem known_losses (j : ℕ) : Known (losses U J j) := by
  refine known_finset fun x => ?_
  simp only [losses,Finset.mem_filter,Finset.mem_univ,true_and,Set.ofPred_mem_eq]
  exact J.known _

abbrev Masks (d m : ℕ) := Sites d m × Sites d m

def masks (s : Potential (Torus d m)) : Masks d m := (s.live,s.pending)

theorem known_first (hm : startDepth g ≤ m) : Known (fun ω => masks (firstState T ω)) := by
  have hpend (i : Torus d m) : MeasurableSet {ω | i ∈ (firstState T ω).pending} :=
    (blocks d m g).le _ _ (pending_known T i)
  apply Known.pair _ (known_finset hpend)
  refine known_finset fun i => ?_
  have htag : MeasurableSet {ω : Sample d m | ω.2 i ∈ tagged (rarity d)} :=
    (tagged_meas (rarity d)).preimage ((measurable_pi_apply i).comp measurable_snd)
  have he : {ω | i ∈ (firstState T ω).live} =
      {ω | i ∈ (firstState T ω).pending} ∪ {ω : Sample d m | ω.2 i ∈ tagged (rarity d)}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff,pending_iff]
    exact remains T ω hm i
  rw [he]
  exact (hpend i).union htag.compl

def nextMasks (j : ℕ) (s : Masks d m) (B : Sites d m)
    (M : Inspections d m) (F : Sites d m) : Masks d m :=
  let A := s.2 ∪ (B ∩ s.1)
  let D := rollback j A s.1 M F
  let V := removed j A s.1 M F
  (s.1 \ V,(A ∪ (D ∩ s.1)) \ V)

theorem masks_next (j : ℕ) (ω : Sample d m) (s : Potential (Torus d m)) :
    masks (nextState W U J R j ω s) =
      nextMasks (j+1) (masks s) (losses U J j ω) (R.inspect (j+1) ω) (bad J (j+1) ω) := by
  simp only [masks,nextState,commit,Potential.complete,Potential.markPending,removed_union]
  rfl

theorem known_masks (hm : startDepth g ≤ m) (j : ℕ) :
    Known (fun ω => masks (states W T U J R j ω)) := by
  induction j with
  | zero => exact known_first T hm
  | succ k ih =>
    by_cases h : startDepth g ≤ k
    · simp only [states_next W T U J R h,masks_next]
      have hh := (ih.pair (known_losses U J k)).pair
        ((known_inspections R (k+1)).pair (known_bad J (k+1)))
      exact hh.apply (fun a => nextMasks (k+1) a.1.1 a.1.2 a.2.1 a.2.2)
    · simp only [states,if_neg h]
      exact known_first T hm

theorem known_pending (hm : startDepth g ≤ m) (j : ℕ) (x : Torus d m) :
    MeasurableSet {ω | x ∈ (states W T U J R j ω).pending} :=
  (known_masks W T U J R hm j).test (fun a => x ∈ a.2)

def program (hd : 2 ≤ d) (hk : d ≤ startDepth g) (hm : 4 * startDepth g ≤ m)
    (hc : (d:ℝ) ≤ Ch) (hcell : ∀ i, J.cells W g H i) : Program W T U Ch where
  J := J
  cells := hcell
  states := states W T U J R
  first := states_first W T U J R
  visible := known_pending W T U J R (by omega)
  actions := fun k h _ ω => action W T U J R hd (by omega) hk hc k h ω
  ordinary := ae_of_all _ fun ω k h _ => action_actual W T U J R hd (by omega) hk hc k h ω

variable (hd : 2 ≤ d) (hk : d ≤ startDepth g) (hm : 4 * startDepth g ≤ m)
    (hc : (d:ℝ) ≤ Ch) (hcell : ∀ i, J.cells W g H i)

theorem program_live (hg : 0 < g) (hs : g ≤ 1) (ω : Sample d m) :
    Fintype.card (Torus d m) ≤
      2 * ((program W T U J R hd hk hm hc hcell).states m ω).live.card :=
  live_half W T U J R hd hg hs hk hm ω

end Anderson.Scheduling.Schedule.Replay
