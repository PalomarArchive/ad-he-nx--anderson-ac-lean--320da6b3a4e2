module

public import General.BlockReject
public import General.FirstState
public import General.FreeStream

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional product law after all preliminary rollbacks, even for
the as yet unused component at tagged sites. On coupled sites this
component is exactly the site potential of the original random field. -/
noncomputable section
namespace Anderson.Scheduling
open Split Seeds OAI.Anderson MeasureTheory Set
open scoped ENNReal Classical

variable {P : Law} {d m n : ℕ} {g : ℝ} (W : Split P (rarity d))
variable {A : Set (Sample d m)}

theorem joint_fresh {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f : Stream → X} (hf : MeasurePreserving f streamLaw ν)
    (hA : MeasurableSet[blocks d m g n] A) (ha : 0 < (W.random (ranks capacity) _).real A) :
    MeasurePreserving (fun ω : Sample d m => fun i => f (seeds i ω))
      (W.conditioned (ranks capacity) A) (Measure.pi (fun _ : Torus d m => ν)) := by
  let Q := ranks capacity
  haveI := W.conditioned_prob Q ha
  have h : Measurable (fun ω : Sample d m => fun i => f (seeds i ω)) :=
    Measurable.of_eval fun i => hf.measurable.comp (W.seeds_preserve Q i).measurable
  refine ⟨h,?_⟩
  symm
  apply Measure.pi_eq
  intro B hB
  let U := fun i => f ⁻¹' B i
  have hU (i) : MeasurableSet (U i) := (hB i).preimage hf.measurable
  have he : (fun ω : Sample d m => fun i => f (seeds i ω)) ⁻¹' (univ.pi B) =
      rectangle U Finset.univ := by
    ext ω
    simp [rectangle,U]
  have h1 : ENNReal.ofReal ((W.random Q _).real A)⁻¹ * W.random Q _ A = 1 := by
    have hh := measure_univ (μ := W.conditioned Q A)
    rw [conditioned,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ] at hh
    exact hh
  have hh (i) : streamLaw (U i) = ν (B i) := hf.measure_preimage (hB i).nullMeasurableSet
  rw [Measure.map_apply h (MeasurableSet.univ_pi hB),he,conditioned,Measure.smul_apply,
    smul_eq_mul,Measure.restrict_apply (rectangle_meas hU _),inter_comm,
    rectangle_free W hA hU,← mul_assoc,h1,one_mul]
  exact Finset.prod_congr rfl fun i _ => hh i

theorem unused_iid (hA : MeasurableSet[blocks d m g n] A)
    (ha : 0 < (W.random (ranks capacity) _).real A) :
    MeasurePreserving (fun ω : Sample d m => fun i => W.reveal.X (seeds i ω))
      (W.conditioned (ranks capacity) A) (Measure.pi (fun _ : Torus d m => W.ρ.μ)) :=
  joint_fresh W W.reveal.sample hA ha

theorem true_on_coupled {C : ℝ} (T : ∀ j : Block d m g, PreScore j C)
    (hm : startDepth g ≤ m) (ω : Sample d m) {i : Torus d m}
    (hi : i ∈ (firstState T ω).live) (hp : i ∉ (firstState T ω).pending) :
    W.sample (ω.2 i) = W.reveal.X (seeds i ω) := by
  have hh := ((remains T ω hm i).mp hi).resolve_left (mt (pending_iff T ω i).mpr hp)
  simp [Split.sample,hh,seeds]

end Anderson.Scheduling
