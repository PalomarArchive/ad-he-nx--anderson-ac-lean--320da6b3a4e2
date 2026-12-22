module

public import AndersonAC.S45.GammaProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Sharp growth in the normalized input, with fixed state bounds.

For a single outcome set A = max 1 |v|, increase √t by the factor A and
divide r by A². The product t r stays fixed. The uniform one-port lemma
then costs A³ for the third-order error. Integrating this error requires
only a second moment and a bound on |v|. -/
noncomputable section
namespace Anderson.Sharp
open MeasureTheory AndersonAC.S45 AndersonAC.AgentS45

variable {I : Type} [Fintype I] [DecidableEq I]

def shrink (A : ℝ) (s : AndersonAC.S45.State I) : AndersonAC.S45.State I :=
  ⟨s.g, fun i => s.r i / (A:ℂ)^2⟩

theorem shrink_bound {C A : ℝ} (s : AndersonAC.S45.State I) (x : I)
    (hA : 1 ≤ A) (hs : ‖s.g x x‖ + ‖s.r x‖ ≤ C) :
    ‖(shrink A s).g x x‖ + ‖(shrink A s).r x‖ ≤ C := by
  change ‖s.g x x‖ + ‖s.r x / (A:ℂ)^2‖ ≤ C
  have ha := zero_le_one.trans hA
  rw [norm_div,norm_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact (add_le_add_right (div_le_self (norm_nonneg _) (one_le_pow₀ hA)) _).trans hs

theorem shrink_product {A : ℝ} (ha : 0 < A) (t : ℝ) (s : AndersonAC.S45.State I) (x : I) :
    ((t*A^2 : ℝ) : ℂ) * (shrink A s).r x = (t:ℂ) * s.r x := by
  have hn : (A:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [shrink,Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp

theorem shrink_gamma {A t : ℝ} (ha : 0 < A) (ht : 0 < t)
    (s : AndersonAC.S45.State I) (x : I) (y : ℝ) :
    gamma t s x y = (A:ℂ) * gamma (t*A^2) (shrink A s) x y := by
  rw [gamma, gamma, shrink_product ha,Real.sqrt_mul ht.le,Real.sqrt_sq ha.le,
    Complex.ofReal_mul,← mul_div_assoc]
  have hn : (A:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [shrink]
  rw [mul_right_comm (Real.sqrt t : ℂ) (A:ℂ),mul_comm _ (A:ℂ),
    mul_div_mul_left _ _ hn]

theorem shrink_expansion {A : ℝ} (ha : 0 < A) (v ε : ℝ) (r g : ℂ) :
    (v:ℂ) + ε * (r - g * (v:ℂ)^2) =
      (A:ℂ) * (((v/A:ℝ):ℂ) + ((ε*A:ℝ):ℂ) * (r / (A:ℂ)^2 - g * ((v/A:ℝ):ℂ)^2)) := by
  have hn : (A:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp
  <;> ring

def cubic (v : ℝ) := (max 1 |v|)^3

theorem cubic_le {L v : ℝ} (hL : 1 ≤ L) (hv : |v| ≤ L) :
    cubic v ≤ L * (1 + v^2) := by
  have h : (max 1 |v|)^2 ≤ 1 + v^2 := by
    rcases le_total |v| 1 with h|h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h,sq_abs]; linarith
  rw [cubic, pow_succ']
  exact mul_le_mul (max_le hL hv) h (sq_nonneg _) (zero_le_one.trans hL)

set_option maxHeartbeats 1200000 in
theorem pointwise {C L t ε v y : ℝ} (s : AndersonAC.S45.State I) (x : I)
    (hC : 1 ≤ C) (hL : 1 ≤ L) (ht : 0 < t) (hε : 0 < ε) (het : ε^2 = t)
    (hsmall : ε*L < (4*C^2)⁻¹) (hy : ε*v = y) (hv : |v| ≤ L)
    (hs : ‖s.g x x‖ + ‖s.r x‖ ≤ C) :
    (1 + ((y:ℂ) + t * s.r x) * s.g x x ≠ 0) ∧
    ‖gamma t s x y‖ ≤ 4*C*L ∧
    ‖gamma t s x y - ((v:ℂ) + ε * (s.r x - s.g x x * (v:ℂ)^2))‖ ≤
      (10*C^5*t) * cubic v ∧
    ‖gamma t s x y - (v:ℂ)‖ ≤ (6*C^3*ε) * (max 1 |v|)^2 ∧
    ‖gamma t s x y ^ 2 - (v:ℂ)^2‖ ≤ (30*C^4*ε) * cubic v ∧
    |‖gamma t s x y‖^2 - v^2| ≤ (30*C^4*ε) * cubic v := by
  let A := max 1 |v|
  have hA : 1 ≤ A := le_max_left _ _
  have ha := lt_of_lt_of_le zero_lt_one hA
  have hal : A ≤ L := max_le hL hv
  have hv' : |v/A| ≤ C := by
    rw [abs_div,abs_of_pos ha]
    exact (div_le_one_of_le₀ (le_max_right 1 |v|) ha.le).trans hC
  have hε' := (mul_le_mul_of_nonneg_left hal hε.le).trans_lt hsmall
  have hb : (4*C^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have he : ε*A*(v/A) = y := by rw [← hy]; field_simp
  obtain ⟨hd,hγ,hb',hlin,hsq,hnorm⟩ := gamma_pointwise_bounds C (t*A^2) (ε*A) (v/A)
    y (shrink A s) x hC (by positivity) (by positivity) (hε'.le.trans hb) hε'
      (by rw [mul_pow,het]) he hv' (shrink_bound s x hA hs)
  rw [shrink_product ha] at hd
  have hAv : (v:ℂ) = (A:ℂ) * ((v/A:ℝ):ℂ) := by
    exact_mod_cast (mul_div_cancel₀ v ha.ne').symm
  have hAv' : v = A * (v/A) := (mul_div_cancel₀ v ha.ne').symm
  have hna : ‖(A:ℂ)‖ = A := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hg := shrink_gamma ha ht s x y
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg, norm_mul, hna]
    exact (mul_le_mul hal hγ (norm_nonneg _) (zero_le_one.trans hL)).trans_eq (mul_comm _ _)
  · rw [hg, shrink_expansion ha, ← mul_sub,norm_mul,hna]
    exact (mul_le_mul_of_nonneg_left hb' ha.le).trans_eq (by change _ = _ * A^3; ring)
  · rw [hg, hAv, ← mul_sub,norm_mul,hna]
    exact (mul_le_mul_of_nonneg_left hlin ha.le).trans_eq (by change _ = _ * A^2; ring)
  · rw [hg, hAv, mul_pow, mul_pow, ← mul_sub,norm_mul,norm_pow,hna]
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg A)).trans_eq (by change _ = _ * A^3; ring)
  · have hvsq : v^2 = A^2 * (v/A)^2 := by rw [← mul_pow,← hAv']
    rw [hg, norm_mul,hna,mul_pow,hvsq,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg A)]
    exact (mul_le_mul_of_nonneg_left hnorm (sq_nonneg A)).trans_eq (by change _ = _ * A^3; ring)

end Anderson.Sharp
