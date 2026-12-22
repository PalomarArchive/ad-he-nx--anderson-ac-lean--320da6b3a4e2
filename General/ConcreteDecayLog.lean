module

public import General.ConcreteDecayClearing

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Measurable inspection logs obtained from countably many disjoint
trial branches. A branch fixes the current active set and core, so no
dependent choice is needed at the level of random matrices. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory AndersonAC AndersonAC.S78 Scales Split Function
open scoped Classical

variable {d m : ℕ} {t : ℝ}

structure Trials (d m : ℕ) (t : ℝ) where
  K : Type
  countable : Countable K
  domain : K → Set (Sample d m)
  measurable : ∀ k, MeasurableSet (domain k)
  disjoint : Pairwise (Disjoint on domain)
  U : K → Sites d m
  B : ∀ k, Finset (U k)
  r : ∀ k, Sample d m → U k → ℂ
  G : ∀ k, Sample d m → Matrix (U k) (U k) ℂ
  order : ∀ k, U k ≃ Fin (Fintype.card (U k))
  q : ∀ k, S6.StoppedTrial (Ω := Sample d m) (B k) t (r k) (G k) (order k)

namespace Trials
variable (D : Trials d m t)

def inspected (ω : Sample d m) : Sites d m :=
  Finset.univ.filter fun x =>
    ∃ k, ω ∈ D.domain k ∧ x ∈ Metric.edits (D.q k) ((D.q k).stop ω) ω

def failure : Set (Sample d m) :=
  {ω | ∃ k, ω ∈ D.domain k ∧ (D.q k).outcome ω = .fail}

theorem unique {k l : D.K} {ω : Sample d m} (hk : ω ∈ D.domain k) (hl : ω ∈ D.domain l) :
    k = l := by
  by_contra h
  exact Set.disjoint_left.mp (D.disjoint h) hk hl

theorem on_branch {k : D.K} {ω : Sample d m} (hk : ω ∈ D.domain k) :
    D.inspected ω = Metric.edits (D.q k) ((D.q k).stop ω) ω := by
  ext x
  simp only [inspected,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨l,hl,hx⟩
    rwa [D.unique hk hl]
  exact fun hx => ⟨k,hk,hx⟩

theorem off_branch {ω : Sample d m} (h : ¬∃ k, ω ∈ D.domain k) :
    D.inspected ω = ∅ := by
  ext x
  simp only [inspected,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,
    iff_false]
  exact fun ⟨k,hk,_⟩ => h ⟨k,hk⟩

theorem failure_on {k : D.K} {ω : Sample d m} (hk : ω ∈ D.domain k) :
    ω ∈ D.failure ↔ (D.q k).outcome ω = .fail := by
  constructor
  · rintro ⟨l,hl,hx⟩
    rwa [D.unique hk hl]
  exact fun hx => ⟨k,hk,hx⟩

theorem count (ω : Sample d m) : (D.inspected ω).card ≤ heatLimit t := by
  by_cases h : ∃ k, ω ∈ D.domain k
  · obtain ⟨k,hk⟩ := h
    rw [D.on_branch hk]
    exact Metric.edits_size _ _ _ le_rfl
  · rw [D.off_branch h,Finset.card_empty]
    exact Nat.zero_le _

theorem failure_measurable : MeasurableSet D.failure := by
  have := D.countable
  have he : D.failure = ⋃ k, D.domain k ∩ {ω | (D.q k).outcome ω = .fail} := by
    ext ω
    simp [failure]
  rw [he]
  refine MeasurableSet.iUnion fun k => (D.measurable k).inter ?_
  exact (D.q k).outcome_measurable
    (show MeasurableSet ({.fail} : Set S6.TrialOutcome) by trivial)

theorem read (x : Torus d m) : MeasurableSet {ω | x ∈ D.inspected ω} := by
  have := D.countable
  have he : {ω | x ∈ D.inspected ω} = ⋃ k, D.domain k ∩
      ⋃ l, {ω | l < (D.q k).stop ω} ∩ {ω | ((D.q k).pivot l ω).val = x} := by
    ext ω
    simp [inspected,Metric.edits]
  rw [he]
  refine MeasurableSet.iUnion fun k => (D.measurable k).inter (MeasurableSet.iUnion fun l => ?_)
  have hr : MeasurableSet[(D.q k).history l] {ω | l < (D.q k).stop ω} := by
    convert ((D.q k).stopping l).compl using 1
    ext ω
    simp
  have hp : MeasurableSet[(D.q k).history l] {ω | ((D.q k).pivot l ω).val = x} :=
    (D.q k).pivot_predictable l
      (show MeasurableSet {i : D.U k | i.val = x} from (Set.toFinite _).measurableSet)
  exact (D.q k).history.le l _ (hr.inter hp)

end Trials

variable {g : ℝ} (D : ∀ j, Torus d m → Trials d m (level g j m))
  (replacement : ℕ → Sample d m → Torus d m → ℝ)

def trialRecord : Record d m where
  inspect := fun j ω c => (D j c).inspected ω
  read := fun j x y => (D j x).read y
  replacement := replacement

theorem trialRecord_count (J : Journal d m) (ω : Sample d m) :
    CountBound J (trialRecord D replacement) g ω :=
  fun k _ _ c _ => (D k c).count ω

end Anderson.Scheduling.Schedule.Replay
