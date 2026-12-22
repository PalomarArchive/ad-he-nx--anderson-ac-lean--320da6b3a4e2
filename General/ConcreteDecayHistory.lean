module

public import General.ConcreteDecayOutcome
public import General.ConcreteLayoutInput

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Localizing a stopped history to a fixed set of available coordinates.
The history after k queries is observable on the event that the k pivots
all belong to that set. No restriction is needed on the next pivot. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Rescue
open MeasureTheory AndersonAC AndersonAC.S78 Set
open scoped Classical

variable {Ω ι : Type} {N : MeasurableSpace Ω}

@[instance_reducible]
private def localHistory {A : Set Ω} (ha : MeasurableSet[N] A) : MeasurableSpace Ω where
  MeasurableSet' D := MeasurableSet[N] (D ∩ A)
  measurableSet_empty := by rw [empty_inter]; exact MeasurableSet.empty
  measurableSet_compl := by
    intro D hd
    rw [show Dᶜ ∩ A = A \ (D ∩ A) by ext; simp; tauto]
    exact ha.diff hd
  measurableSet_iUnion := by
    intro D hd
    rw [iUnion_inter]
    exact MeasurableSet.iUnion hd

private theorem local_step [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {M : MeasurableSpace Ω} {A : Set Ω} (p : Ω → ι) (x : ι → Ω → ℝ)
    (F : Set ι) (hp : Measurable[M] p) (hx : ∀ i ∈ F, Measurable[N] (x i))
    (h : ∀ D, MeasurableSet[M] D → MeasurableSet[N] (D ∩ A)) :
    ∀ D, MeasurableSet[M ⊔ MeasurableSpace.comap (fun ω => x (p ω) ω) (borel ℝ)] D →
      MeasurableSet[N] (D ∩ ({ω | p ω ∈ F} ∩ A)) := by
  let B := {ω | p ω ∈ F} ∩ A
  have hpF : MeasurableSet[M] {ω | p ω ∈ F} := hp (Set.toFinite F).measurableSet
  have hb : MeasurableSet[N] B := h _ hpF
  have hold : M ≤ localHistory hb := by
    intro D hd
    change MeasurableSet[N] (D ∩ ({ω | p ω ∈ F} ∩ A))
    rw [← inter_assoc]
    exact h _ (hd.inter hpF)
  have hnew : MeasurableSpace.comap (fun ω => x (p ω) ω) (borel ℝ) ≤ localHistory hb := by
    rintro D ⟨S,hS,rfl⟩
    change MeasurableSet[N] (((fun ω => x (p ω) ω) ⁻¹' S) ∩ B)
    have he : ((fun ω => x (p ω) ω) ⁻¹' S) ∩ B =
        ⋃ i : F, ({ω | p ω = i.val} ∩ B) ∩ (x i.val ⁻¹' S) := by
      ext ω
      constructor
      · intro hh
        exact mem_iUnion.mpr ⟨⟨p ω,hh.2.1⟩,⟨rfl,hh.2⟩,hh.1⟩
      · intro hh
        obtain ⟨i,⟨hi,hB⟩,hx⟩ := mem_iUnion.mp hh
        refine ⟨?_,hB⟩
        change x (p ω) ω ∈ S
        rw [show p ω = i.val from hi]
        exact hx
    rw [he]
    refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ (hx _ i.property hS)
    exact hold _ (hp (measurableSet_singleton i.val))
  exact fun D hd => (sup_le hold hnew) D hd

variable [MeasurableSpace Ω] {d m : ℕ} {U : Sites d m}
  {D : Input U Ω} {q : D.trial}

theorem Input.Realizes.local_history (h : D.Realizes q) (F : Sites d m)
    (h₀ : D.F0 ≤ N) (hx : ∀ i : U, i.val ∈ F → Measurable[N] (D.ξ i))
    (k : ℕ) :
    ∀ A, MeasurableSet[q.history k] A →
      MeasurableSet[N] (A ∩ {ω | Metric.edits q k ω ⊆ F}) := by
  induction k with
  | zero =>
    intro A hA
    rw [h.initial] at hA
    simpa [Metric.edits] using h₀ A hA
  | succ k ih =>
    intro A hA
    have he : {ω | Metric.edits q (k+1) ω ⊆ F} =
        {ω | (q.pivot k ω).val ∈ F} ∩ {ω | Metric.edits q k ω ⊆ F} := by
      ext ω
      simp only [Metric.edits,Finset.range_add_one,Finset.image_insert,Finset.insert_subset_iff,
        mem_ofPred,mem_inter_iff]
    rw [he]
    exact local_step (q.pivot k) D.ξ {i | i.val ∈ F} (q.pivot_predictable k) hx ih _
      (h.queries k A hA)

private theorem edit_measurable (q : D.trial) (k : ℕ) (I : Sites d m) :
    MeasurableSet[q.history k] {ω | Metric.edits q k ω = I} := by
  have hm (x : Torus d m) : MeasurableSet[q.history k] {ω | x ∈ Metric.edits q k ω} := by
    have he : {ω | x ∈ Metric.edits q k ω} = ⋃ l : Fin k, {ω | (q.pivot l ω).val = x} := by
      ext ω
      simp [Metric.edits,Fin.exists_iff]
    rw [he]
    exact MeasurableSet.iUnion (fun l =>
      q.history.mono l.isLt.le _ (q.pivot_predictable l
        (Set.toFinite {i : U | i.val = x}).measurableSet))
  have he : {ω | Metric.edits q k ω = I} =
      ⋂ x : Torus d m, {ω | x ∈ Metric.edits q k ω ↔ x ∈ I} := by
    ext ω
    simp [Finset.ext_iff]
  rw [he]
  refine MeasurableSet.iInter fun x => ?_
  by_cases hx : x ∈ I
  · simpa [hx] using hm x
  · simpa [hx,Set.compl_ofPred] using (hm x).compl

theorem Input.Realizes.observed (h : D.Realizes q) (I F : Sites d m) (hsub : I ⊆ F)
    (f : Bool) (h₀ : D.F0 ≤ N) (hx : ∀ i : U, i.val ∈ F → Measurable[N] (D.ξ i)) :
    MeasurableSet[N] {ω | Metric.edits q (q.stop ω) ω = I ∧ (q.outcome ω = .fail ↔ f = true)} := by
  let test := fun k : ℕ => (h.outcome k).choose
  have he : {ω | Metric.edits q (q.stop ω) ω = I ∧ (q.outcome ω = .fail ↔ f = true)} =
      ⋃ k : ℕ, ({ω | q.stop ω = k} ∩ {ω | Metric.edits q k ω = I} ∩
        {ω | test k ω = .fail ↔ f = true}) ∩ {ω | Metric.edits q k ω ⊆ F} := by
    ext ω
    constructor
    · rintro ⟨hi,hf⟩
      refine mem_iUnion.mpr ⟨q.stop ω,⟨⟨rfl,hi⟩,?_⟩,?_⟩
      · rw [(h.outcome (q.stop ω)).choose_spec.2 ω rfl] at hf
        exact hf
      · change Metric.edits q (q.stop ω) ω ⊆ F
        rw [hi]
        exact hsub
    · intro hw
      obtain ⟨k,⟨⟨hk,hi⟩,hf⟩,_⟩ := mem_iUnion.mp hw
      change q.stop ω = k at hk
      change Metric.edits q (q.stop ω) ω = I ∧ _
      rw [hk,(h.outcome k).choose_spec.2 ω hk]
      exact ⟨hi,hf⟩
  rw [he]
  refine MeasurableSet.iUnion fun k => h.local_history F h₀ hx k _ ?_
  have hstop : MeasurableSet[q.history k] {ω | q.stop ω = k} := by
    simpa using q.stopping.measurableSet_eq k
  exact (hstop.inter (edit_measurable q k I)).inter
    ((h.outcome k).choose_spec.1 (show MeasurableSet {v : S6.TrialOutcome |
      v = .fail ↔ f = true} by trivial))

end Anderson.Scheduling.Schedule.Replay.Rescue
