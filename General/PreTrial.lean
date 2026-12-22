module

public import General.TagSweep
public import General.Resample

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional probabilities including the independent permutation space.
All numerical decisions before testing a tile may use the earlier sites. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set OAI.Anderson Filter
open scoped ENNReal Classical

theorem many_measurable {ι : Type} [Finite ι] (p : ℝ) (V : Finset ι) (k : ℕ) :
    MeasurableSet (many p V k) := by
  let B := {U : Finset ι // U ⊆ V ∧ k ≤ U.card}
  have e : many p V k = ⋃ u : B, allTagged p (u : Finset ι) := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun ⟨u,hu,hk,hw⟩ => ⟨⟨u,hu,hk⟩,hw⟩,
      fun ⟨u,hw⟩ => ⟨u,u.property.1,u.property.2,hw⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun _ => seen_meas (allTagged_seen _ _)

theorem tag_measurable {d m : ℕ} (V : Finset (Torus d m)) (R : ℕ) :
    MeasurableSet (tagFailure V R) := by
  refine (many_measurable _ _ _).union ?_
  let B := {x : Fin (R+1) → Torus d m // (∃ u, Follows x u) ∧ Function.Injective x}
  have e : pathFailure (rarity d) V R = ⋃ b : B, many (rarity d)
      (Finset.univ.image b.val ∩ V) (R / divisor d + 1) := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun ⟨x,u,hu,hx,hw⟩ => ⟨⟨x,⟨u,hu⟩,hx⟩,hw⟩,
      fun ⟨b,hw⟩ => b.property.1.elim fun u hu => ⟨b,u,hu,b.property.2,hw⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun _ => many_measurable _ _ _

variable {α β : Type} [mα : MeasurableSpace α] [MeasurableSpace β]

theorem prod_bound (Q : Measure α) (μ : Measure β) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] {A : Set (α × β)} (hA : MeasurableSet A)
    {F : Set β} (hF : MeasurableSet F) {b : ℝ}
    (h : ∀ a : α, μ.real (Prod.mk a ⁻¹' A ∩ F) ≤ μ.real (Prod.mk a ⁻¹' A) * b) :
    (Q.prod μ).real (A ∩ Prod.snd ⁻¹' F) ≤ (Q.prod μ).real A * b := by
  have hm := hA.inter (hF.preimage measurable_snd)
  have fub (D : Set (α × β)) (hd : MeasurableSet D) :
      (Q.prod μ).real D = ∫ a, μ.real (Prod.mk a ⁻¹' D) ∂Q := by
    rw [← integral_indicator_one hd, integral_prod (D.indicator (1 : α × β → ℝ)) ((integrable_const (1 : ℝ)).indicator hd)]
    apply integral_congr_ae
    filter_upwards with a
    rw [← integral_indicator_one (s := Prod.mk a ⁻¹' D) (hd.preimage (measurable_const.prodMk measurable_id))]
    rfl
  have hi (D : Set (α × β)) (hd : MeasurableSet D) :
      Integrable (fun a => μ.real (Prod.mk a ⁻¹' D)) Q := by
    have hh := ((integrable_const (μ := Q.prod μ) (1:ℝ)).indicator hd).integral_prod_left
    apply hh.congr
    filter_upwards with a
    rw [← integral_indicator_one (s := Prod.mk a ⁻¹' D) (hd.preimage (measurable_const.prodMk measurable_id))]
    rfl
  rw [fub _ hm, fub _ hA, ← integral_mul_const]
  exact integral_mono (hi _ hm) ((hi _ hA).mul_const b) h

/-- Conversion from estimates on every retained event to the conditional
expectation inequality used by chronological multiplication. -/
theorem conditional_bound (μ : Measure α) [IsProbabilityMeasure μ] {m : MeasurableSpace α}
    (hm : m ≤ mα) {F : Set α} (hF : MeasurableSet[mα] F) {b : ℝ}
    (h : ∀ A, MeasurableSet[m] A → μ.real (A ∩ F) ≤ μ.real A * b) :
    ∀ᵐ ω ∂μ, μ[F.indicator (fun _ => (1 : ℝ)) | m] ω ≤ b := by
  let f := F.indicator (fun _ => (1 : ℝ))
  have hi : Integrable f μ := (integrable_const _).indicator hF
  have hg : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  refine ae_le_of_ae_le_trim (hm := hm) (f₁ := μ[f | m]) (f₂ := fun _ => b) ?_
  apply ae_le_of_forall_setIntegral_le (Integrable.trim hm integrable_condExp hg)
    (integrable_const _)
  intro A hA _
  rw [← setIntegral_trim hm hg hA, ← setIntegral_trim hm stronglyMeasurable_const hA,
    setIntegral_condExp hm hi hA]
  unfold f
  rw [setIntegral_indicator hF, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one]
  exact h A hA

end Anderson.Split
