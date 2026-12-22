module

public import General.Selector

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Independent uniform seeds and their finite-coordinate filtration. -/
noncomputable section
namespace Anderson.Seeds
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal

abbrev Stream := ℕ → ℝ
def streamLaw : Measure Stream := Measure.infinitePi fun _ : ℕ => unitSeed
instance : IsProbabilityMeasure streamLaw := by unfold streamLaw; infer_instance

def first (n : ℕ) (u : Stream) : (Finset.range n) → ℝ := fun i => u i

@[instance_reducible] def past (n : ℕ) : MeasurableSpace Stream :=
  MeasurableSpace.comap (first n) inferInstance

theorem first_measurable (n : ℕ) : Measurable (first n) :=
  Measurable.of_eval fun i => measurable_pi_apply (i:ℕ)

theorem past_le (n : ℕ) : past n ≤ (inferInstance : MeasurableSpace Stream) := (first_measurable n).comap_le

theorem past_iff {n : ℕ} {S : Set Stream} :
    MeasurableSet[past n] S ↔ ∃ T, MeasurableSet T ∧ first n ⁻¹' T = S :=
  MeasurableSpace.measurableSet_comap

theorem past_mono : Monotone past := by
  intro n m hnm A hA
  obtain ⟨B,hB,rfl⟩ := past_iff.mp hA
  let r : (Finset.range n) → (Finset.range m) :=
    fun i => ⟨i,Finset.mem_range.mpr ((Finset.mem_range.mp i.property).trans_le hnm)⟩
  let R : ((Finset.range m) → ℝ) → (Finset.range n) → ℝ := fun u i => u (r i)
  have hr : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (r i)
  exact past_iff.mpr ⟨R ⁻¹' B,hB.preimage hr,rfl⟩

theorem past_eval (n : ℕ) : Measurable[past (n+1)] (fun u : Stream => u n) := by
  let i : Finset.range (n+1) := ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
  intro S hS
  refine past_iff.mpr ⟨{v : (Finset.range (n+1)) → ℝ | v i ∈ S},?_,rfl⟩
  exact hS.preimage (measurable_pi_apply i)

theorem independent : iIndepFun (fun n (u : Stream) => u n) streamLaw :=
  iIndepFun_infinitePi (P := fun _ : ℕ => unitSeed) (X := fun _ => id)
    (fun _ => measurable_id)

theorem next_independent (n : ℕ) :
    IndepFun (first n) (fun u : Stream => u n) streamLaw := by
  have hd : Disjoint (Finset.range n) ({n} : Finset ℕ) := by simp
  have h := independent.indepFun_finset _ _ hd (fun i => measurable_pi_apply i)
  let i : ({n} : Finset ℕ) := ⟨n,by simp⟩
  exact h.comp measurable_id (measurable_pi_apply i)

theorem uniform_coordinate (n : ℕ) : streamLaw.map (fun u => u n) = unitSeed :=
  Measure.infinitePi_map_eval (fun _ : ℕ => unitSeed) n

theorem fresh (n : ℕ) (A : Set Stream) (hA : MeasurableSet[past n] A)
    (B : Set ℝ) (hB : MeasurableSet B) :
    streamLaw.real (A ∩ {u : Stream | u n ∈ B}) = streamLaw.real A * unitSeed.real B := by
  obtain ⟨S,hS,rfl⟩ := past_iff.mp hA
  have h := (next_independent n).measure_inter_preimage_eq_mul S B hS hB
  have he : streamLaw ((fun u : Stream => u n) ⁻¹' B) = unitSeed B := by
    rw [← Measure.map_apply (measurable_pi_apply n) hB, uniform_coordinate]
  rw [he] at h
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul

/-- On any measurable past event, a new draw has its exact law. -/
theorem fresh_branch {ι : Type} {p : ι → ℝ} (D : Selector p)
    (n : ℕ) (A : Set Stream) (hA : MeasurableSet[past n] A) (i : ι) :
    streamLaw.real (A ∩ {u : Stream | D.select (u n) = i}) = streamLaw.real A * p i := by
  have h := fresh n A hA _ (D.measurable i)
  rw [D.mass] at h
  exact h

end Anderson.Seeds
