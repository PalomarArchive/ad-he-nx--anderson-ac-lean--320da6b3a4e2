module

public import General.ConcreteProgramKernel
public import AndersonAC.S6.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Freshness along an adaptive sequence of distinct pivots. A branch
may retain all previous pivot values. At a still-unqueried site the
whole history, intersected with the unqueried event, uses only the
seed prefix visible at trial entry. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Set MeasurableSpace AndersonAC.S6
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

variable {α ι : Type} [MeasurableSpace α] [DecidableEq ι]

theorem before_empty (i : ι) (n : ℕ) : Before (α := α) i n ∅ :=
  ⟨MeasurableSet.empty,fun _ => @MeasurableSet.empty _ (Seeds.past n)⟩

theorem before_union {i : ι} {n : ℕ} {I : Type} [Countable I]
    {A : I → Set (Experiment α ι)} (h : ∀ a, Before i n (A a)) : Before i n (⋃ a, A a) := by
  refine ⟨MeasurableSet.iUnion fun a => (h a).1,fun z => ?_⟩
  change MeasurableSet[Seeds.past n] ((fun u => insertStream i (z,u)) ⁻¹' (⋃ a, A a))
  rw [preimage_iUnion]
  exact MeasurableSet.iUnion fun a => (h a).2 z

/-- History tests restricted to an event at which the distinguished
site is still unread. -/
@[instance_reducible]
def shield {i : ι} {n : ℕ} {A : Set (Experiment α ι)}
    (h : Before i n A) : MeasurableSpace (Experiment α ι) where
  MeasurableSet' B := Before i n (B ∩ A)
  measurableSet_empty := by rw [empty_inter]; exact before_empty _ _
  measurableSet_compl := by
    intro B hB
    rw [show Bᶜ ∩ A = A \ (B ∩ A) by ext; simp; tauto]
    exact ⟨h.1.diff hB.1,fun z => (h.2 z).diff (hB.2 z)⟩
  measurableSet_iUnion := by
    intro B hB
    rw [iUnion_inter]
    exact before_union hB

variable [Fintype ι]

theorem shield_step {i : ι} {n : ℕ} {A : Set (Experiment α ι)}
    {M : MeasurableSpace (Experiment α ι)}
    (h : ∀ D, MeasurableSet[M] D → Before i n (D ∩ A))
    (p : Experiment α ι → ι) (f : Seeds.Stream → ℝ)
    (ξ : Experiment α ι → ℝ) (E : Set (Experiment α ι))
    (he : MeasurableSet[M] E) (hp : ∀ x, MeasurableSet[M] {ω | p ω = x})
    (hf : Measurable f) (hr : ∀ ω ∈ E, ξ ω = f (seeds (p ω) ω)) :
    let B := {ω | ω ∈ E ∧ p ω ≠ i} ∩ A
    ∀ D, MeasurableSet[M ⊔ MeasurableSpace.comap ξ (borel ℝ)] D → Before i n (D ∩ B) := by
  intro B
  have he' : MeasurableSet[M] {ω | ω ∈ E ∧ p ω ≠ i} := he.inter (hp i).compl
  have hb : Before i n B := h _ he'
  have hold : M ≤ shield hb := by
    intro D hd
    change Before i n (D ∩ B)
    unfold B
    rw [← inter_assoc]
    exact h _ (hd.inter he')
  have hnew : MeasurableSpace.comap ξ (borel ℝ) ≤ shield hb := by
    rintro D ⟨S,hS,rfl⟩
    change Before i n ((ξ ⁻¹' S) ∩ B)
    let T : Set Input := (fun z : Input => f z.2.2) ⁻¹' S
    have ht : MeasurableSet T := hf.comp (measurable_snd.comp measurable_snd) hS
    have hu : (ξ ⁻¹' S) ∩ B =
        ⋃ x : {x : ι // x ≠ i}, ({ω | p ω = x.val} ∩ B) ∩
          {ω : Experiment α ι | ω.2 x.val ∈ T} := by
      ext ω
      constructor
      · intro hw
        refine mem_iUnion.mpr ⟨⟨p ω,hw.2.1.2⟩,⟨rfl,hw.2⟩,?_⟩
        change f (seeds (p ω) ω) ∈ S
        rw [← hr ω hw.2.1.1]
        exact hw.1
      · intro hw
        obtain ⟨x,⟨hpx,hB⟩,hx⟩ := mem_iUnion.mp hw
        refine ⟨?_,hB⟩
        change ξ ω ∈ S
        rw [hr ω hB.1.1, show p ω = x.val from hpx]
        exact hx
    rw [hu]
    exact before_union fun x => Before.inter (hold _ (hp x.val)) (before_other i _ x.property n ht)
  exact fun D hd => (sup_le hold hnew) D hd


namespace Query
variable {I : Type} [Fintype I] [DecidableEq I] [MeasurableSpace I]
    [MeasurableSingletonClass I]
    {core : Finset I} {t : ℝ} {r : Experiment α ι → I → ℂ}
    {g0 : Experiment α ι → Matrix I I ℂ} {order : I ≃ Fin (Fintype.card I)}
    (q : StoppedTrial core t r g0 order) (site : I ↪ ι)

omit [DecidableEq ι] [Fintype ι] [MeasurableSingletonClass I] in
theorem erased (ω : Experiment α ι) {k l : ℕ} (h : k < l) (hl : l ≤ q.stop ω) :
    q.pivot k ω ∉ (q.state l ω).active := by
  induction l, h using Nat.le_induction with
  | base =>
    obtain ⟨_,_,he,_⟩ := q.heat k ω hl
    rw [he]
    simp
  | succ l h ih =>
    obtain ⟨_,_,he,_⟩ := q.heat l ω hl
    rw [he]
    exact fun hx => ih (by omega) (Finset.mem_of_mem_erase hx)

omit [DecidableEq ι] [Fintype ι] [MeasurableSingletonClass I] in
theorem distinct (ω : Experiment α ι) {k l : ℕ} (h : k < l) (hl : l < q.stop ω) :
    site (q.pivot k ω) ≠ site (q.pivot l ω) := by
  intro he
  apply erased q ω h hl.le
  rw [site.injective he]
  exact (q.heat l ω hl).choose

omit [DecidableEq ι] [Fintype ι] [MeasurableSingletonClass I] in
theorem running (k : ℕ) : MeasurableSet[q.history k] {ω | k < q.stop ω} := by
  convert (q.stopping k).compl using 1
  ext ω
  simp

omit [DecidableEq ι] [Fintype ι] in
theorem picked (k : ℕ) (i : ι) : MeasurableSet[q.history k] {ω | site (q.pivot k ω) = i} := by
  have h : MeasurableSet {x : I | site x = i} := (Set.toFinite _).measurableSet
  exact q.pivot_predictable k h

/-- Only the residual read at step k can enlarge the history at k+1.
The choice of pivot is already measurable at k. -/
def QueryOnly : Prop :=
  ∀ k, q.history (k+1) ≤ q.history k ⊔ MeasurableSpace.comap (q.residual k) (borel ℝ)

omit [DecidableEq ι] [Fintype ι] [MeasurableSingletonClass I] in
theorem of_queryHistory
    (h : ∀ k, q.history k ≤ queryHistory (q.history 0) q.pivot q.residual k) :
    QueryOnly q := by
  intro k
  refine (h _).trans (sup_le ((q.history.mono (Nat.zero_le k)).trans le_sup_left) ?_)
  refine iSup_le fun l => iSup_le fun hl => sup_le ?_ ?_
  · exact (q.pivot_predictable l).comap_le.trans
      ((q.history.mono (by have := Finset.mem_range.mp hl; omega)).trans le_sup_left)
  by_cases he : l = k
  · subst l; exact le_sup_right
  · have hh : l+1 ≤ k := by have := Finset.mem_range.mp hl; omega
    exact (q.residual_revealed l).measurable.comap_le.trans
      ((q.history.mono hh).trans le_sup_left)

variable (R : Set (Experiment α ι))

def unqueried (i : ι) : ℕ → Set (Experiment α ι)
  | 0 => R
  | k+1 => {ω | k < q.stop ω ∧ site (q.pivot k ω) ≠ i} ∩ unqueried i k

theorem shielded {n : ℕ} {i : ι} {ρ : ℕ → Experiment α ι → ℝ} (h : ∀ k, q.history (k+1) ≤ q.history k ⊔ MeasurableSpace.comap (ρ k) (borel ℝ))
    (h0 : ∀ A, MeasurableSet[q.history 0] A → Before i n (A ∩ R))
    {f : Seeds.Stream → ℝ} (hf : Measurable f)
    (hξ : ∀ k ω, k < q.stop ω → ρ k ω = f (seeds (site (q.pivot k ω)) ω)) :
    ∀ k A, MeasurableSet[q.history k] A → Before i n (A ∩ unqueried q site R i k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro A ha
    exact shield_step ih _ f (ρ k) _ (running q k) (picked q site k) hf
      (hξ k) A (h k _ ha)

omit [DecidableEq ι] [Fintype ι] [MeasurableSingletonClass I] in
theorem unqueried_iff (ω : Experiment α ι) {k l : ℕ} (h : l ≤ k) (hk : k < q.stop ω) :
    ω ∈ unqueried q site R (site (q.pivot k ω)) l ↔ ω ∈ R := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [unqueried,mem_inter_iff,ih (by omega)]
    exact and_iff_right ⟨by omega,distinct q site ω (by omega) hk⟩

theorem gate {n : ℕ} {ρ : ℕ → Experiment α ι → ℝ} (h : ∀ k, q.history (k+1) ≤ q.history k ⊔ MeasurableSpace.comap (ρ k) (borel ℝ))
    (h0 : ∀ k ω, ω ∈ R → k < q.stop ω →
      ∀ A, MeasurableSet[q.history 0] A → Before (site (q.pivot k ω)) n (A ∩ R))
    {f : Seeds.Stream → ℝ} (hf : Measurable f)
    (hξ : ∀ k ω, k < q.stop ω → ρ k ω = f (seeds (site (q.pivot k ω)) ω))
    (k : ℕ) (i : ι) (A : Set (Experiment α ι)) (ha : MeasurableSet[q.history k] A) :
    Before i n ((A ∩ {ω | k < q.stop ω ∧ site (q.pivot k ω) = i}) ∩ R) := by
  let G := A ∩ {ω | k < q.stop ω ∧ site (q.pivot k ω) = i}
  change Before i n (G ∩ R)
  by_cases hg : (G ∩ R).Nonempty
  · obtain ⟨ω,hω,hR⟩ := hg
    have hu : G ∩ R = G ∩ unqueried q site R i k := by
      ext z
      by_cases hz : z ∈ G
      · change (z ∈ G ∧ z ∈ R) ↔ (z ∈ G ∧ z ∈ unqueried q site R i k)
        have htest := unqueried_iff q site R z le_rfl hz.2.1
        rw [show site (q.pivot k z) = i from hz.2.2] at htest
        rw [htest]
      · simp [hz]
    have hstart : ∀ B, MeasurableSet[q.history 0] B → Before i n (B ∩ R) := by
      rw [← hω.2.2]
      exact h0 k ω hR hω.2.1
    rw [hu]
    exact shielded q site R h hstart hf hξ k _ (ha.inter ((running q k).inter (picked q site k i)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hg]
    exact before_empty _ _

end Query
end Anderson.Split
