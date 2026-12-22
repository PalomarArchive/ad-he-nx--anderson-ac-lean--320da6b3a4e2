module

public import General.Box
public import General.Band
public import General.Representation
public import AndersonAC.Bridge.Characterization
public import AndersonAC.Transport.Sign
public import AndersonAC.Transport.Spectral

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Identify the original functional-calculus formulation with vector
measures of a countably additive spectral resolution. Change the hopping
sign by the parity unitary, which fixes the origin. -/
noncomputable section
namespace Anderson
open MeasureTheory Set AndersonAC AndersonAC.LunaTransport AndersonAC.LunaBridge
open OAI.Anderson

variable {d : ℕ} {T : Anderson.Operator d} {u : State d} {ν : Measure ℝ}

theorem Spectral.moments (h : Spectral T u ν) (hT : IsSelfAdjoint T) :
    AndersonChallenge.IsSpectralMeasure T u ν := by
  refine ⟨h.finite, fun k => ?_⟩
  have hh := h (fun t => t ^ k) (continuous_id.pow k)
  rw [cfc_pow_id (R := ℝ) T k hT] at hh
  exact hh

theorem Spectral.eq_resolution (h : Spectral T u ν) (hT : IsSelfAdjoint T)
    (S : SpectralResolution T) : ν = S.vectorMeasure u :=
  spectralMeasure_eq_vectorMeasure S u (h.moments hT)

theorem resolution_spec (hT : IsSelfAdjoint T) (S : SpectralResolution T) (v : State d) :
    Spectral T v (S.vectorMeasure v) := by
  have h := scalarMeasure_spec hT v
  rwa [← h.eq_resolution hT S]

theorem parity_origin :
    transB (parityUnitary (d := d)) (delta 0) = delta 0 := by
  change parityUnitary.symm (delta (d := d) 0) = delta 0
  rw [parityUnitary_symm_apply]
  apply lp.ext
  funext x
  rw [parityUnitary_apply]
  by_cases hx : x = 0
  · subst x
    simp [parity, siteSum]
  · simp [delta, lp.single_apply, hx]

theorem parity_origin_measure (S : SpectralResolution T) :
    (transportResolution parityUnitary T S 0).vectorMeasure (delta 0) =
      S.vectorMeasure (delta 0) := by
  change (S.vectorMeasure (transB parityUnitary (delta 0))).map (shiftEquiv 0) = _
  rw [parity_origin]
  have hid : (shiftEquiv 0 : ℝ → ℝ) = id := by
    funext x
    exact zero_add x
  rw [hid, Measure.map_id]

/-- Every sample is bounded on the box. On the original space we use the
same null-set convention as in H, so this identity is pointwise. -/
theorem H_boxed (P : Law) (g : ℝ) (ω : Config d) :
    H P g ω = Blueprint.conjugate parityUnitary
      (hamiltonian (g * P.R) (fun i => P.pack (ω i)) + ((0 : ℝ) : ℂ) • 1) := by
  have hz : (0 : ℂ) • (1 : Anderson.Operator d) = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    change (0 : ℂ) • u = 0
    exact zero_smul ℂ u
  rw [Complex.ofReal_zero, hz, add_zero]
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  have he : g * P.R * (P.pack (ω x) : ℝ) = g * P.sample ω x := by
    by_cases hx : |ω x| ≤ P.R
    · rw [P.pack_val hx, Law.rescale, Law.sample, if_pos hx]
      field_simp [P.Rpos.ne']
    · simp [Law.pack, Law.sample, hx]
  rw [H_apply, parity_conjugate_apply]
  rw [show hamiltonian (g * P.R) (fun i => P.pack (ω i)) (parityUnitary f) x =
      hopping d (parityUnitary f) x + (↑(g * P.R * (P.pack (ω x) : ℝ)) : ℂ) *
        parityUnitary f x by
      rw [hamiltonian_apply, hopping_apply_formula]
      simp only [Complex.ofReal_mul, potential]]
  rw [he, mul_add, parity_conj_hopping_apply, hopping_apply_formula, neg_neg,
    parityUnitary_apply]
  change _ + _ = (∑ i : Fin d, (f (x + axis i) + f (x - axis i))) + _
  congr 1
  rw [← mul_assoc, mul_comm (parity x), mul_assoc, ← mul_assoc (parity x),
    parity_sq, one_mul]

theorem band_from_resolution {a b : ℝ} (hab : a < b) (P : Law) (g : ℝ) (ω : Config d)
    (S : SpectralResolution (hamiltonian (g * P.R) (fun i => P.pack (ω i))))
    (hp : S.purelyACOn (Ioo a b)) (hm : Charges (S.vectorMeasure (delta 0)) (Ioo a b)) :
    Band (H P g ω) a b := by
  have hT := H_selfAdjoint P g ω
  rw [H_boxed] at hT ⊢
  let Q := transportResolution parityUnitary _ S 0
  have hm' : Charges (Q.vectorMeasure (delta 0)) (Ioo a b) := by
    rw [show Q.vectorMeasure (delta 0) = _ from parity_origin_measure S]
    exact hm
  have hs := resolution_spec hT Q (delta 0)
  refine ⟨hab, fun _ hE => hm'.subset_spectrum hs hE, ?_, _, hs, hm'⟩
  intro v ρ hρ
  rw [hρ.eq_resolution hT Q]
  change ((S.vectorMeasure (transB parityUnitary v)).map (shiftEquiv 0)).restrict (Ioo a b) ≪ volume
  have hid : (shiftEquiv 0 : ℝ → ℝ) = id := by
    funext x
    exact zero_add x
  rw [hid, Measure.map_id]
  exact hp _

end Anderson
