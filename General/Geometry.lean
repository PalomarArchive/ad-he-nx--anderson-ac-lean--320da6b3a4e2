module

public import General.Condition

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The diameter bound in Lemma 2, formula (2.2). -/
noncomputable section
namespace Anderson.Posterior
open MeasureTheory Set Pruning
open scoped ENNReal

variable {P X Y Q : Law} {root I : Cell} {a : ℝ} {j n : ℕ}

def densityCap (P : Law) (a : ℝ) (j : ℕ) (I : Cell) :=
  P.B / (a * (I.width / 2) / ((j : ℝ)+1+1)^2)

theorem densityCap_pos (P : Law) (ha : 0 < a) (j : ℕ) (I : Cell) :
    0 < densityCap P a j I := by
  have := P.Bpos
  have := I.pos
  unfold densityCap
  positivity

theorem Child.bound (h : Child P I Q) (hP : RegularTree P root a) (hd : Desc root j I) :
    Q.μ ≤ ENNReal.ofReal (densityCap P a j I) • (volume : Measure ℝ) := by
  have hstep {J : Cell} (hn : Native P J Q) (hd' : Desc root (j+1) J)
      (hw : J.width = I.width / 2) :
      Q.μ ≤ ENNReal.ofReal (densityCap P a j I) • (volume : Measure ℝ) := by
    have hl := hP.floor hd' hn.pos
    unfold floorMass at hl
    rw [Nat.cast_succ, hw] at hl
    have := hP.pos
    have := I.pos
    refine dom_mono ?_ hn.density
    exact div_le_div_of_nonneg_left P.Bpos.le (by positivity) hl
  rcases h with h | h
  · exact hstep h hd.left I.width_left
  · exact hstep h hd.right I.width_right

theorem Enclosed.bound (h : Enclosed P I Q) (hP : RegularTree P root a) (hd : Desc root j I) :
    Q.μ ≤ ENNReal.ofReal (densityCap P a j I) • (volume : Measure ℝ) := by
  obtain ⟨X,Y,q,hX,hY,hq,he⟩ := h
  rw [he]
  exact combine_le hq (hX.bound hP hd) (hY.bound hP hd)

theorem Enclosed.variance_lower (h : Enclosed P I Q) (hP : RegularTree P root a)
    (hd : Desc root j I) :
    1 / (32 * densityCap P a j I ^ 2) ≤ Q.variance := by
  let U : Law := { Q with
    B := densityCap P a j I
    Bpos := densityCap_pos P hP.pos j I
    density := h.bound hP hd }
  exact U.variance_lower

def target (n : ℕ) : ℝ := ((1/2:ℝ)^n)^2

theorem target_pos (n : ℕ) : 0 < target n := by unfold target; positivity

theorem target_succ (n : ℕ) : target (n+1) = target n / 4 := by
  unfold target
  rw [pow_succ]
  ring

theorem target_eq (n : ℕ) : target n = (1/4:ℝ)^n := by
  rw [target, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem depth_le (h : Enclosed P I Q) (hd : Desc root j I)
    (hv : Q.variance = target n) (k : ℕ) (hk : root.width ≤ (2:ℝ)^k) : j ≤ n+k := by
  have hw := variance_bound h.inside
  rw [hv, target, hd.width] at hw
  have hb : (1 / 2 : ℝ) ^ n ≤ root.width / 2 ^ j :=
    le_of_sq_le_sq hw (div_nonneg root.pos.le (by positivity))
  rw [one_div, inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at hb
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  rw [pow_add,mul_comm]
  exact hb.trans (mul_le_mul_of_nonneg_right hk (by positivity))

theorem width_at_depth (h : Enclosed P I Q) (hP : RegularTree P root a)
    (hd : Desc root j I) (hv : Q.variance = target n) :
    I.width ≤ (12*P.B/a)*((j:ℝ)+1+1)^2 * (1/2:ℝ)^n := by
  have hc := densityCap_pos P hP.pos j I
  have hs := h.variance_lower hP hd
  rw [hv, target, div_le_iff₀ (by positivity)] at hs
  have hm : 1 ≤ 6*densityCap P a j I*(1/2:ℝ)^n := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith [sq_nonneg (densityCap P a j I * (1/2:ℝ)^n)]
  have he := mul_le_mul_of_nonneg_right hm I.pos.le
  rw [one_mul] at he
  refine he.trans_eq ?_
  have := hP.pos
  have := I.pos
  unfold densityCap
  field_simp
  ring

/-- A single constant controls all posterior supports at all levels. -/
theorem diameter_constant (hP : RegularTree P root a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n j : ℕ) (I : Cell) (Q : Law),
      Desc root j I → Enclosed P I Q → Q.variance = target n →
        I.width ≤ C * ((n:ℝ)+1)^2 * (1/2:ℝ)^n := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt root.width (by norm_num : (1:ℝ) < 2)
  have := P.Bpos
  have := hP.pos
  refine ⟨12*P.B/a*((k:ℝ)+2)^2, by positivity, ?_⟩
  intro n j I Q hd h hv
  have hj : (j:ℝ) ≤ n + (k:ℝ) := by exact_mod_cast depth_le h hd hv k hk.le
  have hx : (j:ℝ)+1+1 ≤ ((k:ℝ)+2)*((n:ℝ)+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  refine (width_at_depth h hP hd hv).trans ?_
  rw [mul_assoc (12*P.B/a) (((k:ℝ)+2)^2) (((n:ℝ)+1)^2), ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (by positivity))
    (by positivity)

end Anderson.Posterior
