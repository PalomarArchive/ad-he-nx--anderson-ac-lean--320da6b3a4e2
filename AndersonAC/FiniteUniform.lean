module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Basic.ENNReal.Inv

/-!
The project uses a probability mass function before passing to measures on
finite coordinate spaces. This construction keeps that interface on Lean 4.35.
-/

@[expose] public section
noncomputable section
namespace AndersonPort
open scoped ENNReal

/-- Each point in a nonempty finite type has mass equal to the reciprocal cardinality. -/
def uniformOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

@[simp] theorem uniformOfFintype_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformOfFintype α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

end AndersonPort
