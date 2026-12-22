module

public import General.Contraction

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Charges on surviving sites are extended by zero before applying the
initial sharp Fourier estimate. No new diagonal weight is needed. -/
noncomputable section
namespace Anderson.Sweep
open AndersonAC.S45
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def zeroLoad (A : Finset ι) (y : A → ℝ) (i : ι) : ℝ :=
  if hi : i ∈ A then y ⟨i,hi⟩ else 0

def pull (A : Finset ι) (Λ : Form ι) : Form A :=
  fun y => Λ (zeroLoad A y)

theorem load_sum (A : Finset ι) (y : A → ℝ) (f : ι → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) :
    (∑ i, f i (zeroLoad A y i)) = ∑ i : A, f i.val (y i) := by
  calc
    _ = ∑ i ∈ A, f i (zeroLoad A y i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ A) ?_
      intro i _ hi
      simp [zeroLoad,hi,hf]
    _ = _ := by
      rw [← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun i _ => by simp [zeroLoad]

theorem load_neutral {A : Finset ι} {y : A → ℝ} (hy : neutral y) :
    neutral (zeroLoad A y) := (load_sum A y (fun _ x => x) (fun _ => rfl)).trans hy

theorem load_one (A : Finset ι) (y : A → ℝ) :
    l1 (zeroLoad A y) = l1 y := load_sum A y (fun _ x => ‖x‖) (fun _ => norm_zero)

theorem load_two (A : Finset ι) (y : A → ℝ) :
    l2sq (zeroLoad A y) = l2sq y :=
  load_sum A y (fun _ x => ‖x‖ ^ 2) (fun _ => by simp)

theorem load_weight (A : Finset ι) (y : A → ℝ) (p : ι → ℝ) :
    (∑ i, zeroLoad A y i ^ 2 / p i ^ 2) = ∑ i : A, y i ^ 2 / p i.val ^ 2 :=
  load_sum A y (fun i x => x ^ 2 / p i ^ 2) (fun _ => by simp)

theorem volume_survives (A : Finset ι) (hn : A.Nonempty)
    (hs : Fintype.card ι ≤ 2 * A.card) :
    1 / (Fintype.card A : ℝ) ≤ 2 * (1 / (Fintype.card ι : ℝ)) := by
  have ha := Finset.card_pos.mpr hn
  have hpos : 0 < Fintype.card ι := ha.trans_le (Finset.card_le_univ A)
  rw [Fintype.card_coe, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hpos)).mpr
  rw [one_mul,mul_one]
  exact_mod_cast hs

end Anderson.Sweep
