module

public import General.CellJobs
public import General.Decisions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Numerical gates for ordinary sweeps and the final pass. Starting from a
schedule of candidate readings, form the rejection events by testing the
actual partial sums. No measurability, detection or coverage hypothesis on
the resulting rejection events is needed.
-/
noncomputable section
namespace Anderson.Scheduling
open Scales Split MeasureTheory Function Set OAI.Anderson AndersonAC.S45 AndersonAC.AgentS45
open scoped Matrix.Norms.L2Operator Classical

variable {P : Law} {d m D n : ℕ} {g H : ℝ} {W : Split P (rarity d)}
variable {A F : Set (Sample d m)}

namespace LaterScore
variable (T : LaterScore W D H g n m A F)

def increment (i : Fin T.s) : ℕ → Sample d m → CMat (Fin (T.dim i)) :=
  letI : NeZero T.N := T.nonempty
  rawOf (M := T.slots.order.sites.card) T.run (fun k ω => T.slots.order.nextSite k ω.1)
    (T.slots.input T.active T.f T.v) T.eval i

def crossing : Set (Sample d m) :=
  {ω | ∃ i N, monitorBudget (level g T.j m) (T.kind i) < ‖partialSum (T.increment i) N ω‖}

include T in
theorem domain_known : MeasurableSet A := by
  letI : NeZero T.N := T.nonempty
  exact (T.slots.history _).le 0 _ T.retained

theorem increment_measurable (i : Fin T.s) (k : ℕ) :
    StronglyMeasurable (T.increment i (k+1)) := by
  letI : NeZero T.N := T.nonempty
  let M := T.slots.history (T.j - startDepth g)
  let V := T.slots.input T.active T.f T.v k
  by_cases hk : k < T.slots.order.sites.card
  · have hr : MeasurableSet {ω | T.run k ω = true} :=
      M.le k _ (T.drive k hk (t := {true}) trivial)
    have hproj : @Measurable (Sample d m) ((Sample d m) × ℝ) inferInstance
        ((M k).prod (borel ℝ)) (fun ω => (ω,V ω)) := by
      have h1 : @Measurable (Sample d m) (Sample d m) inferInstance (M k) id :=
        fun s hs => M.le k s hs
      exact h1.prodMk (T.slots.input_measurable T.active T.f T.v T.mode.measurable k)
    simp only [increment,rawOf,hk,true_and]
    apply StronglyMeasurable.ite hr _ stronglyMeasurable_const
    have he : (fun ω : Sample d m => T.eval i k ω (T.slots.order.nextSite k ω.1) (V ω)) =
        fun ω => ∑ x, if T.slots.order.nextSite k ω.1 = x then T.eval i k ω x (V ω) else 0 := by
      funext ω
      rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
    rw [he]
    refine Finset.stronglyMeasurable_fun_sum _ fun x _ => ?_
    have hset : MeasurableSet {ω : Sample d m | T.slots.order.nextSite k ω.1 = x} :=
      ((T.slots.order.next_meas k).comp measurable_fst) (t := {x}) trivial
    exact StronglyMeasurable.ite hset ((T.measurable i k x).comp_measurable hproj)
      stronglyMeasurable_const
  · simp only [increment,rawOf,hk,false_and,if_false]
    exact stronglyMeasurable_const

theorem crossing_known : MeasurableSet T.crossing := by
  have hm (i : Fin T.s) (N : ℕ) : StronglyMeasurable (partialSum (T.increment i) N) :=
    Finset.stronglyMeasurable_fun_sum _ (fun k _ => T.increment_measurable i k)
  simp only [crossing,Set.setOf_exists]
  exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (hm i n).norm.measurable)

def detect {U B : Set (Sample d m)} (hu : MeasurableSet[T.entryInfo] U)
    (h : U ∩ B ⊆ T.crossing) : LaterScore W D H g n m U B :=
  { T with retained := hu, detects := fun _ hω => h hω }

end LaterScore

namespace Schedule

/-- At one address, following a fixed finite history, disjoint cells
select a numerical test. No cell means no job at this address. -/
structure Menu (W : Split P (rarity d)) (g H : ℝ) (m i : ℕ) where
  Key : Type
  [count : Countable Key]
  domain : Key → Set (Sample d m)
  separate : Pairwise (Disjoint on domain)
  test : ∀ k, LaterScore W (2*d) H g (decode d m i).1.1 m (domain k) ∅
  earlier : ∀ k, blocks d m g (Anderson.Scheduling.count d m g) ≤ (test k).entryInfo

attribute [instance] Menu.count

namespace Menu
variable {i : ℕ} (M : Menu W g H m i)

def empty (W : Split P (rarity d)) (g H : ℝ) (m i : ℕ) : Menu W g H m i where
  Key := Empty
  domain := Empty.elim
  separate := fun k => Empty.elim k
  test := fun k => Empty.elim k
  earlier := fun k => Empty.elim k

def rejection : Set (Sample d m) := ⋃ k, M.domain k ∩ (M.test k).crossing

theorem known : MeasurableSet M.rejection :=
  .iUnion fun k => (M.test k).domain_known.inter (M.test k).crossing_known

theorem reject_iff (k : M.Key) {ω : Sample d m} (h : ω ∈ M.domain k) :
    ω ∈ M.rejection ↔ ω ∈ (M.test k).crossing := by
  constructor
  · intro hn
    obtain ⟨l,hl,hr⟩ := mem_iUnion.mp hn
    have e : k = l := by
      by_contra he
      exact Set.disjoint_left.mp (M.separate he) h hl
    exact e.symm ▸ hr
  · exact fun hr => mem_iUnion.mpr ⟨k,h,hr⟩

end Menu

variable (D : Decisions (Sample d m))

def logbook : Journal d m where
  event a := D.event ((decode d m).symm a)
  known a := D.measurable_event _

@[simp] theorem event_at (i : ℕ) : (logbook D).event (decode d m i) = D.event i := by
  simp [logbook]

/-- At a shuffled address each earlier word selects its own menu.
Tests at other addresses may use different rules, including heat pivots. -/
def shuffled (W : Split P (rarity d)) (g H : ℝ) (i : ℕ) : Prop :=
  ∃ L : Word i → Menu W g H m i, (∀ b, D.ask i b = (L b).rejection) ∧
    ∀ (b : Word i) (k : (L b).Key) (l : Fin i),
      MeasurableSet[((L b).test k).entryInfo]
        ((L b).domain k ∩ D.ask l.val (b.before l))

theorem cells_of_shuffled (i : ℕ) (hs : shuffled D W g H i) :
    (logbook D).cells W g H i := by
  obtain ⟨L,heq,h⟩ := hs
  let K := Σ b : Word i, (L b).Key
  let R (k : K) := (L k.1).domain k.2 ∩ D.branch k.1
  refine ⟨K,inferInstance,R,?_,?_,?_,?_⟩
  · exact fun k => ((L k.1).test k.2).domain_known.inter (D.measurable_branch k.1)
  · rintro ⟨b,k⟩ ⟨a,l⟩ hkl
    by_cases he : b = a
    · subst a
      exact ((L b).separate (show k ≠ l by intro h'; subst l; exact hkl rfl)).mono
        inter_subset_left inter_subset_left
    · exact (D.distinct he).mono inter_subset_right inter_subset_right
  · intro ω hω
    rw [event_at,D.event_eq] at hω
    obtain ⟨b,hb,hb'⟩ := mem_iUnion.mp hω
    rw [heq b] at hb'
    obtain ⟨k,hk,_⟩ := mem_iUnion.mp hb'
    exact mem_iUnion.mpr ⟨⟨b,k⟩,hk,hb⟩
  · rintro ⟨b,k⟩ _
    let T := (L b).test k
    have hR : MeasurableSet[T.entryInfo] (R ⟨b,k⟩) :=
      D.observable b T.retained (h b k)
    have hdet : R ⟨b,k⟩ ∩ (logbook D).event (decode d m i) ⊆ T.crossing := by
      rintro ω ⟨⟨hk,hb⟩,hf⟩
      rw [event_at,D.event_iff] at hf
      change D.history i ω = b at hb
      rw [hb,heq b] at hf
      exact ((L b).reject_iff k hk).mp hf
    refine ⟨T.detect hR hdet,(L b).earlier k,?_⟩
    intro l hl
    change MeasurableSet[T.entryInfo] (R ⟨b,k⟩ ∩ (logbook D).event (decode d m l))
    rw [event_at]
    by_cases he : b ⟨l,hl⟩ = true
    · have hsub : R ⟨b,k⟩ ⊆ D.event l :=
        fun _ hω => (D.earlier_flag (b := b) hω.2 ⟨l,hl⟩).mpr he
      rwa [inter_eq_self_of_subset_left hsub]
    · have hd : Disjoint (R ⟨b,k⟩) (D.event l) :=
        Set.disjoint_left.mpr fun _ hω he' =>
          he ((D.earlier_flag (b := b) hω.2 ⟨l,hl⟩).mp he')
      rw [hd.inter_eq]
      exact @MeasurableSet.empty _ T.entryInfo

end Schedule
end Anderson.Scheduling
