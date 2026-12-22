module

public import General.Law
public import AndersonAC.Density

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale any compactly supported law onto the reference interval.
Only one-coordinate domination is used, even for an infinite lattice. -/
noncomputable section
namespace Anderson.Law
open MeasureTheory Set OAI.Anderson
open scoped ENNReal

variable (P : Law)

def rescale (x : ℝ) : ℝ := x * P.R⁻¹

theorem rescale_mem {x : ℝ} (h : |x| ≤ P.R) : P.rescale x ∈ Icc (-1 : ℝ) 1 := by
  apply abs_le.mp
  rw [rescale, ← div_eq_mul_inv, abs_div, abs_of_pos P.Rpos]
  exact (div_le_iff₀ P.Rpos).mpr (by simpa)

def pack (x : ℝ) : SingleSite :=
  ⟨if |x| ≤ P.R then P.rescale x else 0, by
    split
    · exact P.rescale_mem (by assumption)
    · exact ⟨by norm_num, by norm_num⟩⟩

theorem pack_meas : Measurable P.pack := by
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (measurable_id.mul_const _) measurable_const

theorem pack_val {x : ℝ} (hx : |x| ≤ P.R) : (P.pack x : ℝ) = P.rescale x :=
  if_pos hx

theorem pack_map :
    (P.μ.map P.pack).map (fun v : SingleSite => (v : ℝ)) = P.μ.map P.rescale := by
  rw [Measure.map_map measurable_subtype_coe P.pack_meas]
  apply Measure.map_congr
  exact P.support.mono fun _ hx => P.pack_val hx

theorem pack_dom :
    P.μ.map P.pack ≤ ENNReal.ofReal (2 * (P.B * P.R)) • uniformSite := by
  refine Measure.le_iff.mpr fun S hS => ?_
  let f : SingleSite → ℝ := fun v => (v : ℝ)
  have he : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hm := he.measurableSet_image.mpr hS
  have hi : f '' S ⊆ Icc (-1 : ℝ) 1 := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hleft : P.μ.map P.pack S = P.μ (P.rescale ⁻¹' (f '' S)) := by
    have hh := he.map_apply (P.μ.map P.pack) (f '' S)
    rw [he.injective.preimage_image, P.pack_map, Measure.map_apply
      (show Measurable P.rescale from measurable_id.mul_const _) hm] at hh
    exact hh.symm
  have hright : uniformSite S = (2 : ℝ≥0∞)⁻¹ * volume (f '' S) := by
    have hh := he.map_apply uniformSite (f '' S)
    rw [he.injective.preimage_image, uniformSite_map_val, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hm, inter_eq_left.mpr hi] at hh
    exact hh.symm
  rw [hleft, Measure.smul_apply, smul_eq_mul, hright]
  refine (P.density _).trans_eq ?_
  unfold rescale
  rw [Measure.smul_apply, smul_eq_mul, Real.volume_preimage_mul_right
    (inv_ne_zero P.Rpos.ne'), inv_inv, abs_of_pos P.Rpos, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul P.Bpos.le, ENNReal.ofReal_ofNat]
  calc
    _ = ((2 : ℝ≥0∞) * 2⁻¹) * (ENNReal.ofReal P.B * (ENNReal.ofReal P.R * volume (f '' S))) := by
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]

@[instance_reducible] def boxed : SiteLaw where
  μ := P.μ.map P.pack
  probability := inferInstance
  D := 2 * (P.B * P.R)
  pos := mul_pos (by norm_num) (mul_pos P.Bpos P.Rpos)
  domination := P.pack_dom

theorem pack_iid (d : ℕ) :
    MeasurePreserving (fun ω : Config d => fun i => P.pack (ω i))
      (P.iid d) (@boxLaw P.boxed d) where
  measurable := Measurable.of_eval fun i => P.pack_meas.comp (measurable_pi_apply i)
  map_eq := Measure.infinitePi_map_pi (fun _ : Site d => P.μ)
    (f := fun _ => P.pack) (fun _ => P.pack_meas)

end Anderson.Law
