module

public import General.Mixture
public import General.Reweight

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! States of the conditional reveal. A state may be a mixture of the
two normalized child restrictions. A single occupied child is allowed. -/
noncomputable section
namespace Anderson.Posterior
open MeasureTheory Set Pruning
open scoped ENNReal

structure Native (P : Law) (I : Cell) (Q : Law) : Prop where
  pos : 0 < P.μ.real I.region
  eq : Q.μ = ENNReal.ofReal (P.μ.real I.region)⁻¹ • P.μ.restrict I.region

variable {P X Y Q : Law} {I : Cell} {q : ℝ}

theorem native_exists (P : Law) (I : Cell) (hp : 0 < P.μ.real I.region) :
    ∃ Q : Law, Native P I Q := by
  let t := P.μ.real I.region
  have ht : 0 < t := hp
  let Q : Law := {
    μ := ENNReal.ofReal t⁻¹ • P.μ.restrict I.region
    prob := by
      rw [isProbabilityMeasure_iff_real, measureReal_ennreal_smul_apply, measureReal_restrict_apply_univ,
        ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
      exact inv_mul_cancel₀ ht.ne'
    R := P.R
    Rpos := P.Rpos
    support := P.support.filter_mono
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _).ae_le
    B := t⁻¹ * P.B
    Bpos := mul_pos (inv_pos.mpr ht) P.Bpos
    density := by
      intro S
      have h := (Measure.restrict_le_self (μ := P.μ) (s := I.region) S).trans (P.density S)
      rw [Measure.smul_apply, smul_eq_mul] at h
      rw [Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), mul_assoc]
      exact mul_le_mul_right h _ }
  exact ⟨Q,hp,rfl⟩

theorem Native.inside (h : Native P I Q) : ∀ᵐ x ∂Q.μ, x ∈ I.region := by
  rw [h.eq]
  exact (ae_restrict_mem (μ := P.μ) I.meas).filter_mono
    ((Measure.absolutelyContinuous_refl _).smul_left _).ae_le

theorem Native.scaled (h : Native P I Q) :
    ENNReal.ofReal (P.μ.real I.region) • Q.μ = P.μ.restrict I.region := by
  rw [h.eq, smul_smul, ← ENNReal.ofReal_mul h.pos.le, mul_inv_cancel₀ h.pos.ne',
    ENNReal.ofReal_one, one_smul]

theorem Native.density (h : Native P I Q) :
    Q.μ ≤ ENNReal.ofReal (P.B / P.μ.real I.region) • (volume : Measure ℝ) := by
  rw [h.eq, div_eq_mul_inv, mul_comm P.B]
  intro S
  have hh := (Measure.restrict_le_self (μ := P.μ) (s := I.region) S).trans (P.density S)
  rw [Measure.smul_apply, smul_eq_mul] at hh
  rw [Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr h.pos.le), mul_assoc]
  exact mul_le_mul_right hh _

def Child (P : Law) (I : Cell) (X : Law) : Prop :=
  Native P I.left X ∨ Native P I.right X

def Enclosed (P : Law) (I : Cell) (Q : Law) : Prop :=
  ∃ (X Y : Law) (q : ℝ), Child P I X ∧ Child P I Y ∧ q ∈ Icc 0 1 ∧ Q.μ = combine q X.μ Y.μ

theorem Child.inside (h : Child P I Q) : ∀ᵐ x ∂Q.μ, x ∈ I.region := by
  rcases h with h | h
  · exact h.inside.mono fun _ hx => I.left_sub hx
  · exact h.inside.mono fun _ hx => I.right_sub hx

theorem Enclosed.inside (h : Enclosed P I Q) : ∀ᵐ x ∂Q.μ, x ∈ I.region := by
  obtain ⟨X,Y,q,hX,hY,_,he⟩ := h
  rw [he]
  exact combine_ae hX.inside hY.inside

theorem Child.enclosed (h : Child P I Q) : Enclosed P I Q :=
  ⟨Q,Q,1,h,h,⟨zero_le_one,le_rfl⟩,by simp [combine]⟩

theorem Native.enclosed (h : Native P I Q) : Enclosed P I Q := by
  have hs : P.μ.real I.region = P.μ.real I.left.region + P.μ.real I.right.region := by
    rw [← I.split, measureReal_union I.disj I.right.meas]
  have hr : P.μ.restrict I.region = P.μ.restrict I.left.region + P.μ.restrict I.right.region := by
    rw [← I.split, Measure.restrict_union I.disj I.right.meas]
  have ht := h.pos
  rcases (measureReal_nonneg (μ := P.μ) (s := I.left.region)).eq_or_lt with hl | hl
  · have hz := Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff).mp hl.symm)
    have hR : Native P I.right Q := by
      refine ⟨by linarith, ?_⟩
      rw [h.eq, hr, hz, zero_add, hs, ← hl, zero_add]
    exact Child.enclosed (Or.inr hR)
  rcases (measureReal_nonneg (μ := P.μ) (s := I.right.region)).eq_or_lt with hy | hy
  · have hz := Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff).mp hy.symm)
    have hL : Native P I.left Q := by
      refine ⟨by linarith, ?_⟩
      rw [h.eq, hr, hz, add_zero, hs, ← hy, add_zero]
    exact Child.enclosed (Or.inl hL)
  obtain ⟨X,hX⟩ := native_exists P I.left hl
  obtain ⟨Y,hY⟩ := native_exists P I.right hy
  let q := P.μ.real I.left.region / P.μ.real I.region
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos hl ht).le, (div_le_one ht).mpr (by linarith)⟩
  have h1 : (P.μ.real I.region)⁻¹ * P.μ.real I.left.region = q := by
    unfold q
    rw [div_eq_inv_mul]
  have h2 : (P.μ.real I.region)⁻¹ * P.μ.real I.right.region = 1-q := by
    have hc := inv_mul_cancel₀ ht.ne'
    have hh := congrArg (fun x => (P.μ.real I.region)⁻¹*x) hs
    rw [mul_add] at hh
    linarith
  refine ⟨X,Y,q,Or.inl hX,Or.inr hY,hq,?_⟩
  rw [h.eq, hr, ← hX.scaled, ← hY.scaled, smul_add, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
    h1, h2]
  rfl

theorem root_enclosed {a : ℝ} (h : RegularTree P I a) : Enclosed P I P := by
  have hm : P.μ.real I.region = 1 := by
    rw [← measureReal_restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem h.full, probReal_univ]
  refine Native.enclosed ⟨by rw [hm]; norm_num, ?_⟩
  rw [hm, inv_one, ENNReal.ofReal_one, one_smul, Measure.restrict_eq_self_of_ae_mem h.full]

theorem mean_mem (h : ∀ᵐ x ∂Q.μ, x ∈ I.region) : Q.mean ∈ Icc I.lo I.hi := by
  constructor
  · have hh := integral_mono_ae (integrable_const I.lo) Q.id_int (h.mono fun _ hx => hx.1.le)
    simpa [Law.mean] using hh
  · have hh := integral_mono_ae Q.id_int (integrable_const I.hi) (h.mono fun _ hx => hx.2)
    simpa [Law.mean] using hh

theorem deviation (h : ∀ᵐ x ∂Q.μ, x ∈ I.region) {x : ℝ} (hx : x ∈ Icc I.lo I.hi) :
    |x - Q.mean| ≤ I.width := by
  have hm := mean_mem h
  unfold Cell.width
  exact abs_le.mpr ⟨by linarith [hx.1, hm.2], by linarith [hx.2, hm.1]⟩

theorem variance_bound (h : ∀ᵐ x ∂Q.μ, x ∈ I.region) : Q.variance ≤ I.width^2 := by
  have hh := integral_mono_ae Q.centered_sq_int (integrable_const (I.width^2))
    (h.mono fun _ hx => sq_le_sq.mpr
      ((deviation h ⟨hx.1.le,hx.2⟩).trans (le_abs_self _)))
  simpa [Law.variance] using hh

end Anderson.Posterior
