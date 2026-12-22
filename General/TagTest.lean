module

public import General.Tagged

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A conditional counting bound for the two tag tests of Lemma 3.
We permit arbitrary retained events depending on previously inspected sites. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set ProbabilityTheory Seeds
open scoped ENNReal Classical

variable {P : Law} {p : ℝ} (W : Split P p)
variable {ι : Type}

def onSites (S : Finset ι) (ω : ι → Input) : S → Input := fun i => ω i

def Seen (S : Finset ι) (A : Set (ι → Input)) : Prop :=
  ∃ B, MeasurableSet B ∧ onSites S ⁻¹' B = A

theorem seen_meas {S : Finset ι} {A : Set (ι → Input)} (h : Seen S A) :
    MeasurableSet A := by
  obtain ⟨B,hB,rfl⟩ := h
  exact hB.preimage (Measurable.of_eval fun i => measurable_pi_apply (i:ι))

theorem fresh_sites {S T : Finset ι} (hST : Disjoint S T)
    {A B : Set (ι → Input)} (ha : Seen S A) (hb : Seen T B) :
    (W.ensemble ι).real (A ∩ B) = (W.ensemble ι).real A * (W.ensemble ι).real B := by
  obtain ⟨E,hE,rfl⟩ := ha
  obtain ⟨F,hF,rfl⟩ := hb
  have hi : IndepFun (onSites S) (onSites T) (W.ensemble ι) :=
    (W.iid ι).indepFun_finset S T hST (fun i => measurable_pi_apply i)
  exact (congrArg ENNReal.toReal (hi.measure_inter_preimage_eq_mul E F hE hF)).trans
    ENNReal.toReal_mul

def allTagged (p : ℝ) (U : Finset ι) : Set (ι → Input) :=
  ⋂ i ∈ U, (fun ω : ι → Input => ω i) ⁻¹' tagged p

theorem allTagged_seen (p : ℝ) (U : Finset ι) : Seen U (allTagged p U) := by
  let B : Set (U → Input) := ⋂ i : U, (fun ω : U → Input => ω i) ⁻¹' tagged p
  refine ⟨B,MeasurableSet.iInter (fun i => (tagged_meas p).preimage (measurable_pi_apply i)),?_⟩
  ext ω
  simp only [B,allTagged,mem_preimage,mem_iInter,onSites]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.property⟩

theorem allTagged_probability (U : Finset ι) :
    (W.ensemble ι).real (allTagged p U) = p ^ U.card := by
  have he (i : ι) : W.ensemble ι ((fun ω : ι → Input => ω i) ⁻¹' tagged p) =
      ENNReal.ofReal p := by
    rw [← Measure.map_apply (measurable_pi_apply i) (tagged_meas p),
      W.coordinate,W.tagged_mass]
  have h := (W.iid ι).measure_inter_preimage_eq_mul U
    (sets := fun _ => tagged p) (fun _ _ => tagged_meas p)
  unfold allTagged Measure.real
  rw [h]
  simp_rw [he,Finset.prod_const,ENNReal.toReal_pow,ENNReal.toReal_ofReal W.hp.le]

def many (p : ℝ) (V : Finset ι) (k : ℕ) : Set (ι → Input) :=
  {ω | ∃ U : Finset ι, U ⊆ V ∧ k ≤ U.card ∧ ω ∈ allTagged p U}

theorem many_iff (p : ℝ) (V : Finset ι) (k : ℕ) (ω : ι → Input) :
    ω ∈ many p V k ↔ k ≤ (V.filter (fun i => ω i ∈ tagged p)).card := by
  classical
  constructor
  · rintro ⟨U,hU,hk,h⟩
    exact hk.trans (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨hU hi,mem_iInter₂.mp h i hi⟩)
  · intro h
    exact ⟨_,Finset.filter_subset _ _,h,mem_iInter₂.mpr fun i hi => (Finset.mem_filter.mp hi).2⟩

theorem many_bound {S V : Finset ι} (hSV : Disjoint S V)
    {A : Set (ι → Input)} (ha : Seen S A) (k : ℕ) :
    (W.ensemble ι).real (A ∩ many p V k) ≤
      (W.ensemble ι).real A * (2:ℝ)^V.card * p^k := by
  classical
  let B (U : Finset ι) := if k ≤ U.card then A ∩ allTagged p U else ∅
  have hsub : A ∩ many p V k ⊆ ⋃ U ∈ V.powerset, B U := by
    rintro ω ⟨ha',U,hu,hk,h⟩
    exact mem_iUnion₂.mpr ⟨U,Finset.mem_powerset.mpr hu,by simp [B,hk,ha',h]⟩
  calc
    _ ≤ ∑ U ∈ V.powerset, (W.ensemble ι).real (B U) :=
      (measureReal_mono (μ := W.ensemble ι) hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _U ∈ V.powerset, (W.ensemble ι).real A * p^k := by
      apply Finset.sum_le_sum
      intro U hU
      by_cases hk : k ≤ U.card
      · have hd : Disjoint S U := hSV.mono_right (Finset.mem_powerset.mp hU)
        rw [show B U = _ from if_pos hk, W.fresh_sites hd ha (allTagged_seen p U),
          W.allTagged_probability]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one W.hp.le W.small.le hk)
          measureReal_nonneg
      · simp only [B, if_neg hk, measureReal_empty]
        exact mul_nonneg measureReal_nonneg (pow_nonneg W.hp.le _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul,Finset.card_powerset]
      push_cast
      ring

end Anderson.Split
