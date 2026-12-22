module

public import General.TagTest

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Choose p once, before the coupling. The test probabilities have a
geometric bound, with no concentration input needed for the volume test. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds
open scoped ENNReal Classical

def divisor (d : ℕ) := 100 * 2^d
def base (d : ℕ) : ℝ := 16 * (d:ℝ)
def rarity (d : ℕ) : ℝ := (base d)⁻¹ ^ (2 * divisor d)

theorem divisor_ge (d : ℕ) : 8 ≤ divisor d := by
  have hh : 0 < (2:ℕ)^d := by positivity
  unfold divisor
  omega

theorem base_ge {d : ℕ} (hd : 1 ≤ d) : 16 ≤ base d := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold base
  linarith

theorem rarity_range {d : ℕ} (hd : 1 ≤ d) : 0 < rarity d ∧ rarity d < 1 := by
  have hb : 1 < base d := by linarith [base_ge hd]
  have hp := inv_pos.mpr (lt_trans zero_lt_one hb)
  have he : 0 < 2 * divisor d := by have := divisor_ge d; omega
  exact ⟨pow_pos hp _,pow_lt_one₀ hp.le (inv_lt_one_of_one_lt₀ hb) he.ne'⟩

theorem rarity_decay {d n k : ℕ} (hd : 1 ≤ d) (hk : n ≤ divisor d * k) :
    rarity d ^ k ≤ ((base d)⁻¹ ^ 2)^n := by
  have hb : 1 < base d := by linarith [base_ge hd]
  unfold rarity
  rw [← pow_mul,← pow_mul,mul_assoc]
  exact pow_le_pow_of_le_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hb).le
    (Nat.mul_le_mul_left _ hk)

theorem path_decay {d R : ℕ} (hd : 1 ≤ d) :
    (2*(d:ℝ))^R * 2^(R+1) * rarity d^(R / divisor d + 1) ≤ 2 * (1/2:ℝ)^R := by
  have hb := base_ge hd
  have hi : 0 < base d := by linarith
  have hpow : R ≤ divisor d * (R / divisor d + 1) := by
    have hh := Nat.lt_div_mul_add (a := R) (b := divisor d) (by have := divisor_ge d; omega)
    rw [mul_add,mul_one,mul_comm (divisor d)]
    omega
  have hbase : 2 * (d:ℝ) * 2 * ((base d)⁻¹ ^ 2) ≤ 1/2 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    unfold base at *
    nlinarith
  refine (mul_le_mul_of_nonneg_left (rarity_decay hd hpow) (by positivity)).trans ?_
  calc
    _ = 2 * (2*(d:ℝ)*2*((base d)⁻¹^2))^R := by rw [pow_succ]; simp only [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (by norm_num)

theorem volume_decay {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    (2:ℝ)^N * rarity d^(N / 8 + 1) ≤ (1/2:ℝ)^N := by
  have hb := base_ge hd
  have hi : 0 < base d := by linarith
  have hpow : N ≤ divisor d * (N / 8 + 1) := by
    exact (show N ≤ 8 * (N / 8 + 1) by omega).trans (Nat.mul_le_mul_right _ (divisor_ge d))
  refine (mul_le_mul_of_nonneg_left (rarity_decay hd hpow) (by positivity)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith

variable {ι : Type} {P : Law} {d : ℕ} (W : Split P (rarity d))

theorem volume_test (hd : 1 ≤ d) {S V : Finset ι} (hSV : Disjoint S V)
    {A : Set (ι → Input)} (ha : Seen S A) :
    (W.ensemble ι).real (A ∩ many (rarity d) V (V.card / 8 + 1)) ≤
      (W.ensemble ι).real A * (1/2:ℝ)^V.card := by
  refine (W.many_bound hSV ha _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (volume_decay hd _) measureReal_nonneg

/-- Each inspected path contributes only the subset of its vertices in
this tile. Repetitions are unnecessary, so a family may be indexed by
any finite set of codes for walks. -/
theorem path_test {J : Type} (hd : 1 ≤ d) {S V : Finset ι} (hSV : Disjoint S V)
    {A : Set (ι → Input)} (ha : Seen S A) (R : ℕ)
    (codes : Finset J) (trace : J → Finset ι) (locality : ∀ i ∈ codes, trace i ⊆ V)
    (length : ∀ i ∈ codes, (trace i).card ≤ R+1)
    (K : ℝ) (hK : 0 ≤ K) (card : (codes.card : ℝ) ≤ K * (2*(d:ℝ))^R) :
    (W.ensemble ι).real (A ∩ ⋃ i ∈ codes, many (rarity d) (trace i) (R / divisor d + 1)) ≤
      (W.ensemble ι).real A * K * (2 * (1/2:ℝ)^R) := by
  let k := R / divisor d + 1
  let μ := W.ensemble ι
  have hμ : 0 ≤ μ.real A := measureReal_nonneg
  have hp := W.hp
  have hsub : (A ∩ ⋃ i ∈ codes, many (rarity d) (trace i) k) ⊆
      ⋃ i ∈ codes, (A ∩ many (rarity d) (trace i) k) := by
    rintro ω ⟨ha',h⟩
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨i,hi,ha',hu⟩
  refine (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le codes _).trans ?_)
  calc
    _ ≤ ∑ _i ∈ codes, μ.real A * 2^(R+1) * (rarity d)^k := by
      refine Finset.sum_le_sum fun i hi => (W.many_bound (hSV.mono_right (locality i hi)) ha k).trans ?_
      gcongr
      · norm_num
      · exact length i hi
    _ = (codes.card:ℝ) * (μ.real A * 2^(R+1) * (rarity d)^k) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ K * (2*(d:ℝ))^R * (μ.real A * 2^(R+1) * (rarity d)^k) :=
      mul_le_mul_of_nonneg_right card (by positivity)
    _ = μ.real A * K * ((2*(d:ℝ))^R * 2^(R+1) * (rarity d)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (path_decay hd) (by positivity)

end Anderson.Split
