module

public import General.LemmaTwo

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional atomlessness at a finite prefix. The posterior takes
only finitely many values. On each positive-mass fibre, the law of a
past-measurable observation paired with the terminal value is a product.
The terminal marginal has bounded density, so a measurable graph with
singleton sections has probability zero. -/
noncomputable section
namespace Anderson.Realization
open MeasureTheory Set Seeds
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

variable {ρ : Law} {C : ℝ} (R : Realization ρ C) (n : ℕ)

theorem fibre (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurableSet[past n] {u | R.posterior n u = ν} := by
  let I := range (R.posterior n)
  have : Countable I := (R.finite n).countable.to_subtype
  have sep (μ : I) : ∃ B, μ.val.real B = ν.real B → μ.val = ν := by
    by_cases h : μ.val = ν
    · exact ⟨∅,fun _ => h⟩
    by_contra! h'
    apply h
    obtain ⟨u,hu⟩ := μ.property
    have : IsProbabilityMeasure μ.val := hu ▸ R.probability n u
    apply Measure.ext
    intro B _
    exact (ENNReal.toReal_eq_toReal_iff _ _).mp (h' B).1 |>.resolve_right (by
      rintro (⟨_,he⟩|⟨he,_⟩) <;> exact measure_ne_top _ _ he)
  choose B hB using sep
  have he : {u | R.posterior n u = ν} =
      ⋂ μ : I, {u | (R.posterior n u).real (B μ) = ν.real (B μ)} := by
    ext u
    simp only [mem_iInter,mem_ofPred_eq]
    exact ⟨fun h μ => by rw [h],fun h => hB ⟨_,u,rfl⟩ (h _)⟩
  rw [he]
  exact MeasurableSet.iInter fun μ => measurableSet_eq_fun
    (R.measurable n (B μ)) measurable_const

variable {n} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem rectangle {E : Set Stream} (hE : MeasurableSet[past n] E)
    (hν : ∀ u ∈ E, R.posterior n u = ν)
    {B : Set ℝ} (hB : MeasurableSet B) :
    streamLaw ((R.X ⁻¹' B) ∩ E) = streamLaw E * ν B := by
  let F : Set Stream := R.X ⁻¹' B
  have hF : MeasurableSet F := hB.preimage R.sample.measurable
  have hL : streamLaw[F.indicator (1 : Stream → ℝ) | past n] =ᵐ[streamLaw]
      fun u => (R.posterior n u).real B := by
    have he : F.indicator (1 : Stream → ℝ) = fun u => B.indicator (1 : ℝ → ℝ) (R.X u) := by
      funext u
      by_cases h : R.X u ∈ B <;> simp [F,h]
    rw [he]
    exact R.law n B hB
  have hI : Integrable (F.indicator (1 : Stream → ℝ)) streamLaw :=
    (integrable_const (1:ℝ)).indicator hF
  have he := integral_congr_ae (μ := streamLaw.restrict E)
    (f := streamLaw[F.indicator (1 : Stream → ℝ) | past n]) (g := fun _ => ν.real B)
    (by
      filter_upwards [ae_restrict_of_ae hL,ae_restrict_mem (past_le n _ hE)] with u h hu
      rw [h,hν u hu])
  rw [setIntegral_condExp (past_le n) hI hE,integral_indicator_one hF,setIntegral_const,
    smul_eq_mul,measureReal_def,Measure.restrict_apply hF,measureReal_def,measureReal_def,
    ← ENNReal.toReal_mul] at he
  exact (ENNReal.toReal_eq_toReal_iff _ _).mp he |>.resolve_right (by
    rintro (⟨_,h⟩|⟨h,_⟩)
    · exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _) h
    · exact measure_ne_top _ _ h)

variable {α : Type} [MeasurableSpace α] {f : Stream → α}

theorem joint (hf : Measurable[past n] f) :
    let E := {u | R.posterior n u = ν}
    ((streamLaw.restrict E).map f).prod ν =
      (streamLaw.restrict E).map (fun u => (f u,R.X u)) := by
  intro E
  have hf' := hf.mono (past_le n) le_rfl
  have hm := hf'.prodMk R.sample.measurable
  apply Measure.prod_eq
  intro A B hA hB
  rw [Measure.map_apply hm (hA.prod hB),Measure.map_apply hf' hA,
    Measure.restrict_apply ((hA.prod hB).preimage hm),
    Measure.restrict_apply (hA.preimage hf')]
  have he : (fun u => (f u,R.X u)) ⁻¹' (A ×ˢ B) ∩ E = R.X ⁻¹' B ∩ (f ⁻¹' A ∩ E) := by
    ext; simp; tauto
  rw [he]
  exact R.rectangle ((hA.preimage hf).inter (R.fibre n ν)) (fun _ hu => hu.2) hB

theorem atomless {E : Set Stream} (hE : MeasurableSet[past n] E)
    (hν : ∀ u ∈ E, R.posterior n u = ν) (hp : streamLaw E ≠ 0) : NullSingletonClass ν := by
  constructor
  intro x
  have hb : ρ.μ {x} = 0 := by
    refine le_antisymm ((ρ.density _).trans ?_) bot_le
    simp [Measure.smul_apply]
  have hzero := R.sample.measure_preimage (measurableSet_singleton x).nullMeasurableSet
  have hz : streamLaw E * ν {x} = 0 := by
    rw [← R.rectangle hE hν (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (hzero.trans hb)
  exact (mul_eq_zero.mp hz).resolve_left hp

theorem avoid (hf : Measurable[past n] f)
    {D : Set (α × ℝ)} (hD : MeasurableSet D)
    (hu : ∀ a, (Prod.mk a ⁻¹' D).Subsingleton) :
    ∀ᵐ u ∂streamLaw, (f u,R.X u) ∉ D := by
  let I := range (R.posterior n)
  have : Countable I := (R.finite n).countable.to_subtype
  let E := fun ν : I => {u | R.posterior n u = ν.val}
  let H := fun u => (f u,R.X u)
  have hH : Measurable H := (hf.mono (past_le n) le_rfl).prodMk R.sample.measurable
  have hzero (ν : I) : ∀ᵐ u ∂streamLaw, u ∈ E ν → H u ∉ D := by
    obtain ⟨u,hu'⟩ := ν.property
    have : IsProbabilityMeasure ν.val := hu' ▸ R.probability n u
    have hE := R.fibre n ν.val
    refine (ae_restrict_iff (hD.preimage hH).compl).mp ?_
    by_cases hp : streamLaw (E ν) = 0
    · rw [Measure.restrict_eq_zero.mpr hp]; simp
    have := R.atomless hE (ν := ν.val) (fun _ hh => hh) hp
    rw [ae_iff]
    change streamLaw.restrict (E ν) {u | ¬H u ∉ D} = 0
    simp only [not_not]
    change streamLaw.restrict (E ν) (H ⁻¹' D) = 0
    rw [← Measure.map_apply hH hD]
    change ((streamLaw.restrict {u | R.posterior n u = ν.val}).map
      (fun u => (f u,R.X u))) D = 0
    rw [← R.joint (ν := ν.val) hf,Measure.prod_apply hD]
    simp only [fun a => (hu a).measure_zero ν.val,lintegral_zero]
  filter_upwards [ae_all_iff.mpr hzero] with u hu'
  exact hu' ⟨_,u,rfl⟩ rfl

end Anderson.Realization
