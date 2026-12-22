module

public import General.Tagged
public import General.ScaledInput

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Isolate one stream from the whole finite product, leaving the scheduling
randomness and all other sites untouched. The extra copy of the input at
the selected site is ignored. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds
open scoped ENNReal

variable {P : Law} {p : ℝ} (W : Split P p)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def replace (i : ι) (z : (ι → Input) × Input) (j : ι) : Input :=
  if j = i then z.2 else z.1 j

theorem replace_meas (i : ι) : Measurable (replace i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · simpa only [replace,h,ite_true] using
      (measurable_snd : Measurable (Prod.snd : (ι → Input) × Input → _))
  · simpa only [replace,h,ite_false,Function.comp_def] using
      ((measurable_pi_apply j).comp
        (measurable_fst : Measurable (Prod.fst : (ι → Input) × Input → _)))

theorem replace_preserves (i : ι) :
    MeasurePreserving (replace i) ((W.ensemble ι).prod W.site) (W.ensemble ι) := by
  refine ⟨replace_meas i,?_⟩
  unfold ensemble
  rw [Measure.infinitePi_eq_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  let t (j : ι) := if j = i then univ else s j
  have he : replace i ⁻¹' (univ.pi s) = (univ.pi t) ×ˢ s i := by
    ext z
    constructor
    · intro hz
      have hh : ∀ j ∈ (univ : Set ι), replace i z j ∈ s j := hz
      refine ⟨fun j _ => ?_,by simpa [replace] using hh i trivial⟩
      by_cases h : j = i
      · simp [t,h]
      · simpa [t,replace,h] using hh j trivial
    · rintro ⟨he,hz⟩ j _
      by_cases h : j = i
      · subst j
        simpa [replace] using hz
      · simpa [replace,t,h] using he j trivial
  rw [Measure.map_apply (replace_meas i) (MeasurableSet.univ_pi hs),he,
    Measure.prod_prod,Measure.pi_pi]
  rw [← Finset.prod_erase_mul _ (fun j => W.site (s j)) (Finset.mem_univ i)]
  congr 1
  rw [← Finset.mul_prod_erase _ (fun j => W.site (t j)) (Finset.mem_univ i)]
  rw [show t i = univ by simp [t],measure_univ,one_mul]
  exact Finset.prod_congr rfl fun j hj => by simp [t,(Finset.mem_erase.mp hj).1]

variable {α : Type} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]

abbrev Experiment (α ι : Type) := α × (ι → Input)
def random (ι : Type) : Measure (Experiment α ι) := Q.prod (W.ensemble ι)
instance (ι : Type) : IsProbabilityMeasure (W.random Q ι) := by unfold random; infer_instance

abbrev Exterior (α ι : Type) := (Experiment α ι × ℝ) × ℝ
def exterior (ι : Type) : Measure (Exterior α ι) := ((W.random Q ι).prod unitSeed).prod W.τ.μ

instance (ι : Type) : IsProbabilityMeasure (W.exterior Q ι) := by unfold exterior; infer_instance

def insertStream (i : ι) (z : Exterior α ι × Stream) : Experiment α ι :=
  (z.1.1.1.1,replace i (z.1.1.1.2,z.1.1.2,z.1.2,z.2))

theorem insert_preserves (i : ι) :
    MeasurePreserving (insertStream i) ((W.exterior Q ι).prod streamLaw) (W.random Q ι) := by
  have h₁ := measurePreserving_prodAssoc ((W.random Q ι).prod unitSeed) W.τ.μ streamLaw
  have h₂ := measurePreserving_prodAssoc (W.random Q ι) unitSeed (W.τ.μ.prod streamLaw)
  have h₃ := measurePreserving_prodAssoc Q (W.ensemble ι) W.site
  have h₄ : MeasurePreserving (Prod.map (id : α → α) (replace i))
      (Q.prod ((W.ensemble ι).prod W.site)) (Q.prod (W.ensemble ι)) := by
    refine ⟨measurable_id.prodMap (replace_meas i),?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id (replace_meas i),
      Measure.map_id, (W.replace_preserves i).map_eq]
  exact h₄.comp (h₃.comp (h₂.comp h₁))

def seeds (i : ι) (ω : Experiment α ι) := (ω.2 i).2.2

@[simp] theorem seeds_insert (i : ι) (z : Exterior α ι × Stream) :
    seeds i (insertStream i z) = z.2 := by simp [seeds,insertStream,replace]

theorem seeds_preserve (i : ι) : MeasurePreserving (seeds i) (W.random Q ι) streamLaw := by
  have hm : Measurable (seeds (α := α) i) :=
    measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨hm,?_⟩
  rw [← (W.insert_preserves Q i).map_eq,Measure.map_map hm (W.insert_preserves Q i).measurable]
  have he : seeds i ∘ (insertStream (α := α) i) = Prod.snd := funext (seeds_insert i)
  rw [he]
  exact measurePreserving_snd.map_eq

end Anderson.Split
