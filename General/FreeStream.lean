module

public import General.PortStart

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Any retained block event is independent of every single seed
stream, even after imposing measurable restrictions on all other
streams. This suffices to recover the full conditional product law. -/
noncomputable section
namespace Anderson.Scheduling
open Split Seeds OAI.Anderson MeasureTheory Set
open scoped ENNReal Classical

variable {P : Law} {d m n : ℕ} {g : ℝ} (W : Split P (rarity d))
variable {A : Set (Sample d m)}

theorem free_stream (i : Torus d m) (hA : MeasurableSet A)
    (hu : ∀ (z : Exterior (Tape capacity) (Torus d m)) (s : Stream),
      insertStream i (z,s) ∈ A ↔ insertStream i (z,0) ∈ A)
    {B : Set Stream} (hB : MeasurableSet B) :
    W.random (ranks capacity) _ (A ∩ (seeds i ⁻¹' B)) =
      W.random (ranks capacity) _ A * streamLaw B := by
  let Q := ranks capacity
  let V := {z : Exterior (Tape capacity) (Torus d m) | insertStream i (z,0) ∈ A}
  have hh := W.insert_preserves Q i
  have he : insertStream i ⁻¹' A = V ×ˢ (univ : Set Stream) := by
    ext z
    simp [V,hu]
  have hf : insertStream i ⁻¹' (A ∩ (seeds i ⁻¹' B)) = V ×ˢ B := by
    rw [preimage_inter,he]
    ext z
    simp
  have hm := (W.seeds_preserve Q i).measurable
  change W.random Q _ _ = W.random Q _ _ * _
  rw [← hh.map_eq,Measure.map_apply hh.measurable (hA.inter (hB.preimage hm)),
    Measure.map_apply hh.measurable hA,hf,he,Measure.prod_prod,Measure.prod_prod,
    measure_univ,mul_one]

def rectangle (B : Torus d m → Set Stream) (L : Finset (Torus d m)) : Set (Sample d m) :=
  {ω | ∀ i ∈ L, seeds i ω ∈ B i}

theorem rectangle_meas {B : Torus d m → Set Stream} (hB : ∀ i, MeasurableSet (B i))
    (L : Finset (Torus d m)) : MeasurableSet (rectangle B L) := by
  unfold rectangle
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  exact (hB i).preimage (show Measurable (seeds (α := Tape capacity) i) from
    measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))

theorem rectangle_free (hA : MeasurableSet[blocks d m g n] A)
    {B : Torus d m → Set Stream} (hB : ∀ i, MeasurableSet (B i))
    (L : Finset (Torus d m)) :
    W.random (ranks capacity) _ (A ∩ rectangle B L) =
      W.random (ranks capacity) _ A * ∏ i ∈ L, streamLaw (B i) := by
  induction L using Finset.induction_on with
  | empty => simp [rectangle]
  | @insert i L hi ih =>
    have he : A ∩ rectangle B (insert i L) = (A ∩ rectangle B L) ∩ (seeds i ⁻¹' B i) := by
      ext ω
      simp [rectangle]
      tauto
    have hu (z : Exterior (Tape capacity) (Torus d m)) (s : Stream) :
        insertStream i (z,s) ∈ A ∩ rectangle B L ↔ insertStream i (z,0) ∈ A ∩ rectangle B L := by
      have hh : Agrees g n (insertStream i (z,s)) (insertStream i (z,0)) := by
        refine ⟨fun _ _ _ => rfl,?_⟩
        intro x _
        by_cases hx : x = i <;> simp [insertStream,replace,hx]
      have hseed (x : Torus d m) (hx : x ∈ L) :
          seeds x (insertStream i (z,s)) = seeds x (insertStream i (z,0)) := by
        have hn : x ≠ i := fun e => hi (e ▸ hx)
        simp [seeds,insertStream,replace,hn]
      rw [mem_inter_iff,mem_inter_iff,hA.2 _ _ hh]
      exact and_congr_right' (forall_congr' fun x => forall_congr' fun hx => by rw [hseed x hx])
    rw [he,free_stream W i (((blocks d m g).le n _ hA).inter (rectangle_meas hB L))
      hu (hB i),ih,Finset.prod_insert hi]
    ac_rfl

end Anderson.Scheduling
