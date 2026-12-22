module

public import General.Spectral

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Spectral formulation of the interval claim. All quantification over
vectors is in the complex Hilbert space of the infinite lattice. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {a b : ℝ} {ν : Measure ℝ} {T : Operator d}

def Charges (ν : Measure ℝ) (I : Set ℝ) : Prop :=
  ∀ l r : ℝ, l < r → Ioo l r ⊆ I → 0 < ν (Ioo l r)

/-- If a whole interval missed the spectrum, its continuous tent function
would vanish in the functional calculus. -/
theorem Charges.subset_spectrum {u : State d} (h : Charges ν (Ioo a b))
    (hν : Spectral T u ν) {E : ℝ} (hE : E ∈ Ioo a b) : (E : ℂ) ∈ spectrum ℂ T := by
  apply spectrum.algebraMap_mem ℂ (R := ℝ)
  by_contra hn
  have hopen : IsOpen (Ioo a b ∩ (spectrum ℝ T)ᶜ) :=
    isOpen_Ioo.inter (spectrum.isClosed T).isOpen_compl
  obtain ⟨l, r, hlr, hsub⟩ := hopen.exists_Ioo_subset ⟨E, hE, hn⟩
  have ht := tent_continuous l r
  have hp : 0 < ∫ t, tent l r t ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => le_max_left _ _) (hν _ ht).1).mpr
    exact (h l r hlr (fun _ hx => (hsub hx).1)).trans_le
      (measure_mono fun x hx => (tent_pos_iff.mpr hx).ne')
  have hz : cfc (tent l r) T = 0 := by
    rw [← cfc_const_zero ℝ T]
    apply cfc_congr
    intro x hx
    apply le_antisymm _ (le_max_left _ _)
    exact le_of_not_gt (fun hpos => (hsub (tent_pos_iff.mp hpos)).2 hx)
  rw [(hν _ ht).2, hz, ContinuousLinearMap.zero_apply, inner_zero_right, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- The subspace assertion is stated using absolute continuity of every
scalar spectral measure on the interval. The origin measure is exhibited. -/
structure Band (T : Operator d) (a b : ℝ) : Prop where
  ordered : a < b
  spectrum_mem : ∀ E ∈ Ioo a b, (E : ℂ) ∈ spectrum ℂ T
  pure : ∀ u ν, Spectral T u ν → ν.restrict (Ioo a b) ≪ volume
  origin : ∃ ν, Spectral T (delta 0) ν ∧ Charges ν (Ioo a b)

theorem Band.hasAC (h : Band T a b) (hT : IsSelfAdjoint T) : HasAC T := by
  obtain ⟨ν, hs, hc⟩ := h.origin
  exact hasAC_of_interval hT hs (hc a b h.ordered (Subset.refl _)) (h.pure _ _ hs)

/-- e₂ is a fixed positive parameter from the reference preprint. -/
def leftEdge (d : ℕ) (e₂ : ℝ) :=
  if d = 3 then -6 + e₂ / 2 else -2 * (d : ℝ) + 1 / 200

def rightEdge (d : ℕ) (e₂ : ℝ) :=
  if d = 3 then -6 + e₂ else -2 * (d : ℝ) + 1 / 100

theorem edges_ordered (d : ℕ) {e₂ : ℝ} (he : 0 < e₂) (shift : ℝ) :
    leftEdge d e₂ + shift < rightEdge d e₂ + shift := by
  unfold leftEdge rightEdge
  split <;> linarith

def IntervalClaim (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ g : ℝ, 0 < g → g < g₀ → ∀ᵐ ω ∂P.iid d,
      Band (H P g ω) (leftEdge d e₂ + g * P.mean) (rightEdge d e₂ + g * P.mean)

theorem IntervalClaim.tup0035 {e₂ : ℝ} (h : IntervalClaim e₂) : TUP0035 := by
  intro d hd P
  obtain ⟨g₀, hg₀, hsmall⟩ := h d hd P
  refine ⟨g₀, hg₀, fun g hg hlt => ?_⟩
  filter_upwards [hsmall g hg hlt] with ω hω
  exact hω.hasAC (H_selfAdjoint P g ω)

end Anderson

end

/-! Spectral transport by scalar translation, used to undo centering. -/
noncomputable section
namespace Anderson
open MeasureTheory Set

variable {d : ℕ} {u : State d} {T : Operator d} {ν : Measure ℝ} {a b : ℝ}

theorem Spectral.shift (h : Spectral T u ν) (hT : IsSelfAdjoint T) (c : ℝ) :
    Spectral (T + algebraMap ℝ (Operator d) c) u (ν.map (fun x => x + c)) := by
  intro f hf
  let k := fun x : ℝ => x + c
  have hk : Continuous k := continuous_id.add continuous_const
  have he : cfc k T = T + algebraMap ℝ (Operator d) c := by
    unfold k
    rw [cfc_add_const c (fun x : ℝ => x) T continuousOn_id hT, cfc_id' ℝ T hT]
  obtain ⟨hi, hint⟩ := h (f ∘ k) (hf.comp hk)
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hk.measurable.aemeasurable).mpr hi, ?_⟩
  rw [cfc_comp f k T hT hf.continuousOn hk.continuousOn, he] at hint
  rw [integral_map hk.measurable.aemeasurable hf.aestronglyMeasurable]
  exact hint

theorem ac_shift (h : ν.restrict (Ioo a b) ≪ volume) (c : ℝ) :
    (ν.map (fun x => x + c)).restrict (Ioo (a+c) (b+c)) ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro Z hZ hz
  have hm : Measurable (fun x : ℝ => x + c) := measurable_id.add_const _
  have hn := h ((measure_preimage_add_right volume c Z).trans hz)
  rw [Measure.restrict_apply (hm hZ)] at hn
  have he : (fun x : ℝ => x + c) ⁻¹' Ioo (a+c) (b+c) = Ioo a b := by
    ext x; simp
  rw [Measure.restrict_apply hZ, Measure.map_apply hm (hZ.inter measurableSet_Ioo),
    preimage_inter, he]
  exact hn

theorem Charges.shift (h : Charges ν (Ioo a b)) (c : ℝ) :
    Charges (ν.map (fun x => x + c)) (Ioo (a+c) (b+c)) := by
  intro l r hlr hsub
  have hm : Measurable (fun x : ℝ => x + c) := measurable_id.add_const _
  rw [Measure.map_apply hm measurableSet_Ioo]
  have he : (fun x : ℝ => x + c) ⁻¹' Ioo l r = Ioo (l-c) (r-c) := by
    ext x
    simp only [mem_preimage, mem_Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
  rw [he]
  apply h _ _ (sub_lt_sub_right hlr c)
  intro x hx
  rw [← he] at hx
  have ht := hsub hx
  exact ⟨lt_of_add_lt_add_right ht.1, lt_of_add_lt_add_right ht.2⟩

theorem Band.shift (h : Band T a b) (hT : IsSelfAdjoint T) (c : ℝ)
    (hTc : IsSelfAdjoint (T + algebraMap ℝ (Operator d) c)) :
    Band (T + algebraMap ℝ (Operator d) c) (a+c) (b+c) := by
  obtain ⟨ρ, hρ, hmass⟩ := h.origin
  have hv := hρ.shift hT c
  have hc := hmass.shift c
  refine ⟨add_lt_add_left h.ordered c, fun _ hE => hc.subset_spectrum hv hE,
    ?_, _, hv, hc⟩
  intro v μ hμ
  have ht := hμ.shift hTc (-c)
  rw [map_neg, add_neg_cancel_right] at ht
  have ha := ac_shift (h.pure v _ ht) c
  rw [Measure.map_map (f := fun x => x + -c) (g := fun x => x + c) (measurable_id.add_const c) (measurable_id.add_const (-c))] at ha
  have he : (fun x : ℝ => x + c) ∘ (fun x => x + -c) = id := by funext; simp
  rwa [he, Measure.map_id] at ha

end Anderson
