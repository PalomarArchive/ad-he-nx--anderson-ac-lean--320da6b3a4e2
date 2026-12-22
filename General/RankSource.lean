module

public import General.RankOrbit
public import AndersonAC.FiniteUniform

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Independent finite choices, including arbitrary lengths and binary
signs. The coordinate permutation argument adapts Yao Xu, SignResampling,
under Apache 2.0. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Set
open scoped ENNReal

theorem uniformFinite_map_equiv {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (e : α ≃ α) :
    (AndersonPort.uniformOfFintype α).toMeasure.map e = (AndersonPort.uniformOfFintype α).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_of_finite e) (measurableSet_singleton a)]
  have hpre : e ⁻¹' {a} = {e.symm a} := by
    ext x
    constructor
    · intro hx
      have hh := congrArg e.symm hx
      simpa using hh
    · intro hx
      change x = e.symm a at hx
      change e x = a
      rw [hx, e.apply_symm_apply]
  rw [hpre]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    AndersonPort.uniformOfFintype_apply]

abbrev Tape (b : ℕ → ℕ) := (k : ℕ) → Fin (b k + 1)

def ranks (b : ℕ → ℕ) : Measure (Tape b) :=
  Measure.infinitePi (fun k => (AndersonPort.uniformOfFintype (Fin (b k + 1))).toMeasure)

instance ranks_probability (b : ℕ → ℕ) : IsProbabilityMeasure (ranks b) := by
  unfold ranks
  infer_instance

variable {b : ℕ → ℕ}

def permutations (k : ℕ) (u v : Fin (b k + 1)) (l : ℕ) : Equiv.Perm (Fin (b l + 1)) :=
  Function.update (fun j => Equiv.refl (Fin (b j + 1))) k (Equiv.swap u v) l

def transposeRank (k : ℕ) (u v : Fin (b k + 1)) (z : Tape b) : Tape b :=
  fun l => permutations (b := b) k u v l (z l)

theorem swap_preserves (k : ℕ) (u v : Fin (b k + 1)) :
    MeasurePreserving (transposeRank (b := b) k u v) (ranks b) (ranks b) := by
  have hf (l : ℕ) : Measurable (permutations (b := b) k u v l) :=
    measurable_of_finite _
  constructor
  · apply Measurable.of_eval
    exact fun l => (hf l).comp (measurable_pi_apply l)
  unfold ranks transposeRank
  rw [Measure.infinitePi_map_pi _ hf]
  simp_rw [uniformFinite_map_equiv]

abbrev Trial (b : ℕ → ℕ) (ι : Type) := Split.Experiment (Tape b) ι

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Law} {p : ℝ} (W : Split P p)

def exchange (k : ℕ) (u v : Fin (b k + 1)) : Trial b ι → Trial b ι :=
  Prod.map (transposeRank k u v) id

def draw (k : ℕ) (ω : Trial b ι) := ω.1 k

theorem exchange_measure (k : ℕ) (u v : Fin (b k + 1)) :
    MeasurePreserving (exchange k u v) (W.random (ranks b) ι) (W.random (ranks b) ι) := by
  have h := swap_preserves (b := b) k u v
  refine ⟨h.measurable.prodMap measurable_id,?_⟩
  rw [exchange,Split.random,← Measure.map_prod_map _ _ h.measurable measurable_id,
    Measure.map_id,h.map_eq]

theorem fresh_coordinate {R : Set (Trial b ι)} (hR : MeasurableSet R)
    (hp : 0 < (W.random (ranks b) ι).real R)
    {m : MeasurableSpace (Trial b ι)} (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Trial b ι)))
    (k : ℕ) (hs : ∀ A, MeasurableSet[m] A → ∀ u v : Fin (b k + 1),
      (exchange k u v) ⁻¹' (A ∩ R) = A ∩ R) :
    Fresh (mΩ := Prod.instMeasurableSpace) (W.conditioned (ranks b) R) m (draw k) := by
  letI : MeasurableSpace (Trial b ι) := Prod.instMeasurableSpace
  refine W.fresh_rank (ranks b) hR hp hm (draw k) ?_ ?_
  · intro u
    have hd : Measurable (draw (b := b) (ι := ι) k) := (measurable_pi_apply k).comp measurable_fst
    exact hd (measurableSet_singleton u)
  · intro A hA u v
    refine ⟨exchange k u v,exchange_measure W k u v,?_⟩
    ext ω
    have hh := Set.ext_iff.mp (hs A hA u v) ω
    have he : draw k (exchange k u v ω) = v ↔ draw k ω = u := by
      change permutations (b := b) k u v k (ω.1 k) = v ↔ ω.1 k = u
      rw [permutations,Function.update_self]
      exact (Equiv.swap u v).apply_eq_iff_eq_symm_apply.trans (by simp)
    simp only [mem_preimage,mem_inter_iff,mem_setOf_eq] at hh ⊢
    tauto

end Anderson.Scheduling
