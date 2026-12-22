module

public import AndersonAC.MathImports

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Modified to import only the Mathlib modules needed here.

/-! The Anderson model on the infinite lattice. The support bound only changes the
definition on a null set of configurations. -/
noncomputable section
namespace Anderson
open MeasureTheory
open scoped ENNReal InnerProductSpace lp

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Config (d : ℕ) := Site d → ℝ
abbrev State (d : ℕ) := ℓ²(Site d, ℂ)
abbrev Operator (d : ℕ) := State d →L[ℂ] State d

/-- Domination by a finite multiple of Lebesgue measure expresses the bounded
density assumption without choosing a representative of the density. -/
structure Law where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  R : ℝ
  Rpos : 0 < R
  support : ∀ᵐ s ∂μ, |s| ≤ R
  B : ℝ
  Bpos : 0 < B
  density : μ ≤ ENNReal.ofReal B • (volume : Measure ℝ)

attribute [instance] Law.prob

def Law.mean (P : Law) : ℝ := ∫ s, s ∂P.μ

def Law.iid (P : Law) (d : ℕ) : Measure (Config d) :=
  Measure.infinitePi (fun _ : Site d => P.μ)

instance (P : Law) (d : ℕ) : IsProbabilityMeasure (P.iid d) := by
  unfold Law.iid
  infer_instance

variable {d : ℕ}

theorem ae_product_support (ι : Type) [Countable ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {p : ℝ → Prop} (hp : ∀ᵐ s ∂μ, p s) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ι => μ), ∀ x, p (ω x) := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval_infinitePi (fun _ : ι => μ) i).quasiMeasurePreserving.ae
    (p := p) hp

theorem Law.ae_support (P : Law) (d : ℕ) :
    ∀ᵐ ω ∂P.iid d, ∀ x, |ω x| ≤ P.R :=
  ae_product_support (Site d) P.μ (p := fun s => |s| ≤ P.R) P.support

def axis (i : Fin d) : Site d := Pi.single i 1

def delta (x : Site d) : State d := lp.single 2 x 1

/-- Pullback along a permutation of the lattice. -/
def permute (e : Site d ≃ Site d) : State d →ₗ[ℂ] State d where
  toFun u := ⟨fun x => u (e x), by
    apply memℓp_gen
    exact (e.summable_iff).mpr ((lp.memℓp u).summable (by norm_num))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permute_inner (e : Site d ≃ Site d) (u v : State d) :
    ⟪permute e u, v⟫_ℂ = ⟪u, permute e.symm v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    ← e.tsum_eq (fun x => ⟪u x, (permute e.symm v) x⟫_ℂ)]
  apply tsum_congr
  intro x
  change ⟪u (e x), v x⟫_ℂ = ⟪u (e x), v (e.symm (e x))⟫_ℂ
  rw [e.symm_apply_apply]

def hop (d : ℕ) : State d →ₗ[ℂ] State d :=
  ∑ i : Fin d, let e := Equiv.addRight (axis i)
               permute e + permute e.symm

theorem hop_symmetric (d : ℕ) : (hop d).IsSymmetric := by
  intro u v
  simp only [hop, LinearMap.sum_apply, sum_inner, inner_sum, LinearMap.add_apply,
    inner_add_left, inner_add_right, permute_inner, Equiv.symm_symm]
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm _ _

theorem hop_apply (u : State d) (x : Site d) :
    hop d u x = ∑ i : Fin d, (u (x + axis i) + u (x - axis i)) := by
  simp only [hop, LinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rfl

/-- Real multiplication by a uniformly bounded site function. -/
def diagonal (v : Config d) (hv : ∃ C : ℝ, ∀ x, |v x| ≤ C) :
    State d →ₗ[ℂ] State d where
  toFun u := ⟨fun x => (v x : ℂ) * u x, by
    obtain ⟨C, hC⟩ := hv
    have hu := (lp.memℓp u).summable (by norm_num)
    apply memℓp_gen
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      (hu.mul_left (C ^ (2 : ℝ≥0∞).toReal))
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hC x) ENNReal.toReal_nonneg)
      (by positivity)⟩
  map_add' u w := by
    apply lp.ext
    funext x
    exact mul_add _ _ _
  map_smul' c u := by
    apply lp.ext
    funext x
    exact mul_left_comm _ _ _

theorem diagonal_symmetric (v : Config d) (hv : ∃ C : ℝ, ∀ x, |v x| ≤ C) :
    (diagonal v hv).IsSymmetric := by
  intro u w
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  change ⟪(v x : ℂ) • u x, w x⟫_ℂ = ⟪u x, (v x : ℂ) • w x⟫_ℂ
  simp [mul_left_comm, mul_assoc]

def Law.sample (P : Law) (ω : Config d) (x : Site d) : ℝ :=
  if |ω x| ≤ P.R then ω x else 0

theorem Law.sample_bound (P : Law) (ω : Config d) (x : Site d) :
    |P.sample ω x| ≤ P.R := by
  unfold sample
  split
  · assumption
  · simpa using P.Rpos.le

theorem Law.potential_bound (P : Law) (g : ℝ) (ω : Config d) :
    ∃ C : ℝ, ∀ x : Site d, |g * P.sample ω x| ≤ C := by
  refine ⟨|g| * P.R, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (P.sample_bound ω x) (abs_nonneg g)

/-- Symmetry on all of ℓ² yields a bounded self-adjoint operator by
Hellinger–Toeplitz. The sign of the hopping is positive. -/
def H (P : Law) (g : ℝ) (ω : Config d) : Operator d :=
  ((hop_symmetric d).add (diagonal_symmetric
    (fun x => g * P.sample ω x) (P.potential_bound g ω))).toSelfAdjoint.val

theorem H_selfAdjoint (P : Law) (g : ℝ) (ω : Config d) : IsSelfAdjoint (H P g ω) :=
  ((hop_symmetric d).add (diagonal_symmetric
    (fun x => g * P.sample ω x) (P.potential_bound g ω))).toSelfAdjoint.property

theorem H_apply (P : Law) (g : ℝ) (ω : Config d) (u : State d) (x : Site d) :
    H P g ω u x =
      (∑ i : Fin d, (u (x + axis i) + u (x - axis i))) + ↑(g * P.sample ω x) * u x := by
  rw [← hop_apply]
  rfl

theorem H_ae_formula (P : Law) (g : ℝ) (d : ℕ) :
    ∀ᵐ ω ∂P.iid d, ∀ (u : State d) (x : Site d),
      H P g ω u x =
        (∑ i : Fin d, (u (x + axis i) + u (x - axis i))) + ↑(g * ω x) * u x := by
  filter_upwards [P.ae_support d] with ω hω u x
  rw [H_apply, Law.sample, if_pos (hω x)]

end Anderson
