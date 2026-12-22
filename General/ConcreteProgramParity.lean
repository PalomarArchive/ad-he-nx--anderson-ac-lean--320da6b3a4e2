module

public import General.Numerical

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Transport of the finite certificate between the two hopping signs
by the bipartite parity on a torus of even side. Starting at m = 1 is
enough for both eventual lower bounds and convergence. -/
noncomputable section
namespace Anderson.Raw
open MeasureTheory Set OAI.Anderson AndersonAC
open scoped Classical
set_option maxHeartbeats 1500000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d m : ℕ}

def hopping (x y : Torus d m) : ℂ :=
  ∑ j : Fin d, ((if y = x + torusBasisVector j then (1 : ℂ) else 0) +
                (if y = x - torusBasisVector j then (1 : ℂ) else 0))

/-- The diagonal uses the given real coordinates with no clipping or change of scale. -/
def periodic (positive : Bool) (g : ℝ) (ω : Torus d m → ℝ) :
    Matrix (Torus d m) (Torus d m) ℂ :=
  fun x y => (if positive then hopping x y else -hopping x y) +
    if x = y then ((g * ω x : ℝ) : ℂ) else 0

def color (hm : 1 ≤ m) (x : Torus d m) : ZMod 2 :=
  ZMod.castHom (show 2 ∣ sideLength m from dvd_pow (show 2 ∣ 4 by norm_num) (by omega : 20*m ≠ 0)) (ZMod 2) (∑ j, x j)

theorem color_add (hm : 1 ≤ m) (x : Torus d m) (j : Fin d) :
    color hm (x + torusBasisVector j) = color hm x + 1 := by
  simp only [color,Pi.add_apply,Finset.sum_add_distrib,map_add]
  simp only [torusBasisVector,Pi.single_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_one]

theorem color_sub (hm : 1 ≤ m) (x : Torus d m) (j : Fin d) :
    color hm (x - torusBasisVector j) = color hm x - 1 := by
  simp only [color,Pi.sub_apply,Finset.sum_sub_distrib,map_sub]
  simp only [torusBasisVector,Pi.single_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_one]

def sign (hm : 1 ≤ m) (x : Torus d m) : ℂ :=
  if color hm x = 0 then 1 else -1

theorem sign_mul (hm : 1 ≤ m) (x : Torus d m) : sign hm x * sign hm x = 1 := by
  unfold sign; split <;> simp

theorem sign_add (hm : 1 ≤ m) (x : Torus d m) (j : Fin d) :
    sign hm (x + torusBasisVector j) = -sign hm x := by
  have ha (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
  unfold sign
  rw [color_add]
  rcases ha (color hm x) with h|h <;> simp [h,show (1:ZMod 2) + 1 = 0 by decide]

theorem sign_sub (hm : 1 ≤ m) (x : Torus d m) (j : Fin d) :
    sign hm (x - torusBasisVector j) = -sign hm x := by
  have h := sign_add hm (x - torusBasisVector j) j
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

def twist (s : ι → ℂ) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal s * M * Matrix.diagonal s

theorem diagonal_square (s : ι → ℂ) (h : ∀ i, s i * s i = 1) :
    Matrix.diagonal s * Matrix.diagonal s = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  simp [h]

theorem twist_apply (s : ι → ℂ) (M : Matrix ι ι ℂ) (i j : ι) :
    twist s M i j = s i * M i j * s j := by
  rw [twist,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem twist_diag (s : ι → ℂ) (h : ∀ i, s i * s i = 1) (M : Matrix ι ι ℂ) (i : ι) :
    twist s M i i = M i i := by
  rw [twist_apply,mul_right_comm,h,one_mul]

theorem twist_twist (s : ι → ℂ) (h : ∀ i, s i * s i = 1) (M : Matrix ι ι ℂ) :
    twist s (twist s M) = M := by
  ext i j
  rw [twist_apply,twist_apply,← mul_assoc,← mul_assoc,h,one_mul,mul_assoc,h,mul_one]

theorem twist_inverse (s : ι → ℂ) (h : ∀ i, s i * s i = 1)
    {M G : Matrix ι ι ℂ} (hi : M * G = 1) : twist s M * twist s G = 1 := by
  let D := Matrix.diagonal s
  have hd : D * D = 1 := diagonal_square s h
  change D * M * D * (D * G * D) = 1
  calc
    _ = D * M * (D * D) * G * D := by simp only [Matrix.mul_assoc]
    _ = D * (M * G) * D := by rw [hd,mul_one,Matrix.mul_assoc D M]
    _ = 1 := by rw [hi,mul_one,hd]

theorem twist_certificate (s : ι → ℂ) (h : ∀ i, s i * s i = 1)
    {M : Matrix ι ι ℂ} {E η : ℝ} {b : S9.CertificateBounds}
    (hc : S9.matrixCertificate M E η b) : S9.matrixCertificate (twist s M) E η b := by
  obtain ⟨A,r,G,hA,hr,h₁,h₂,hG⟩ := hc
  let D := Matrix.diagonal fun i => if i ∈ A then r i else 0
  have he : twist s M - (E:ℂ) • 1 - (η:ℂ) • D =
      twist s (M - (E:ℂ) • 1 - (η:ℂ) • D) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.sub_apply,Matrix.sub_apply,twist_diag _ h,twist_diag _ h]
      rfl
    · simp [D,twist_apply,hij]
  refine ⟨A,r,twist s G,hA,hr,?_,?_,?_⟩
  · rw [he]; exact twist_inverse s h h₁
  · rw [he]; exact twist_inverse s h h₂
  · intro i hi
    rw [twist_diag _ h]
    exact hG i hi

theorem twist_periodic (hm : 1 ≤ m) (g : ℝ) (ω : Torus d m → ℝ) :
    twist (sign hm) (periodic false g ω) = periodic true g ω := by
  ext x y
  have hh : sign hm x * (-hopping x y) * sign hm y = hopping x y := by
    unfold hopping
    rw [mul_neg,neg_mul,Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_add,add_mul,neg_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · split
      · next h => rw [h,sign_add,mul_one,mul_neg,sign_mul,neg_neg]
      · simp
    · split
      · next h => rw [h,sign_sub,mul_one,mul_neg,sign_mul,neg_neg]
      · simp
  rw [twist_apply]
  simp only [periodic,Bool.false_eq_true,ite_false,ite_true,mul_add,add_mul,hh]
  by_cases h : x = y
  · subst y
    rw [mul_right_comm (sign hm x) _ (sign hm x),sign_mul,one_mul]
  · simp [h]

theorem certificate_sign_iff (hm : 1 ≤ m) (g E η : ℝ) (b : S9.CertificateBounds)
    (ω : Torus d m → ℝ) :
    S9.matrixCertificate (periodic true g ω) E η b ↔
      S9.matrixCertificate (periodic false g ω) E η b := by
  rw [← twist_periodic hm]
  constructor
  · intro hc
    have hh := twist_certificate (sign hm) (sign_mul hm) hc
    rw [twist_twist _ (sign_mul hm)] at hh
    exact hh
  · exact twist_certificate (sign hm) (sign_mul hm)

end Anderson.Raw
