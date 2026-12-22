module

public import General.PreTrial

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Preliminary failures are recorded at stage n + 1. This file accounts
for that shift and the union of the tag failure with a numerical stop. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set OAI.Anderson Filter AndersonAC.S78
open scoped ENNReal

theorem birthBudget {c a : ℝ} (hc : 0 < c) (hca : 4*c ≤ a) :
    ∀ᶠ n : ℕ in atTop, birthBound a n + birthBound a n ≤ birthBound c (n+1) := by
  have hb : 1 < (4:ℝ)^c := Real.one_lt_rpow (by norm_num) hc
  filter_upwards [eventually_ge_atTop 1,eventually_linear hb 2] with n hn h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : 2 ≤ (4:ℝ)^(c*((n+1:ℕ):ℝ)) := by
    rw [Real.rpow_mul_natCast (by norm_num)]
    exact (show (2:ℝ) ≤ ((4:ℝ)^c)^n by linarith).trans (pow_le_pow_right₀ hb.le (Nat.le_succ n))
  have hs : ((4:ℝ)^(c*((n+1:ℕ):ℝ)))^2 ≤ (4:ℝ)^(a*(n:ℝ)) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hca (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  unfold birthBound
  rw [← two_mul,← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def startBox (m : ℕ) (g : ℝ) {d : ℕ} (j : Label d) := tile m (4^(6*startDepth g)) j

variable {α : Type} [MeasurableSpace α] {d : ℕ} {P : Law}
variable (W : Split P (rarity d)) (Q : Measure α) [IsProbabilityMeasure Q]

/-- Every section at a fixed scheduling seed uses data outside the tile.
The actual inspected subset may depend on the seed. -/
def Unseen {ι : Type} (V : Finset ι) (A : Set (Experiment α ι)) : Prop :=
  ∀ a : α, ∃ S : Finset ι, Disjoint S V ∧ Seen S (Prod.mk a ⁻¹' A)

def preTag (m : ℕ) (g : ℝ) (j : Label d) : Set (Experiment α (OAI.Anderson.Torus d m)) :=
  Prod.snd ⁻¹' tagFailure (startBox m g j) (reach d g m)

def Ready (W : Split P (rarity d)) (g : ℝ) : Prop :=
  ∀ m : ℕ, 4*startDepth g ≤ m →
    ∀ j : Label d, (startBox m g j).Nonempty →
    ∀ S, Disjoint S (startBox m g j) →
    ∀ A, Seen S A →
    (W.ensemble _).real (A ∩ tagFailure (startBox m g j) (reach d g m)) ≤
      (W.ensemble _).real A * birthBound (tagExponent d) (startDepth g)

theorem ready_small (hd : 1 ≤ d) : ∃ t : ℝ, 0 < t ∧ ∀ g, 0 < g → g < t → W.Ready g :=
  W.tag_test_uniform hd

theorem preSlot_bound {g : ℝ} (hr : W.Ready g) {m : ℕ} (hm : 4*startDepth g ≤ m)
    {j : Label d} (hj : (startBox m g j).Nonempty)
    {A F N : Set (Experiment α (OAI.Anderson.Torus d m))} (hA : MeasurableSet A)
    (hu : Unseen (startBox m g j) A)
    (hF : F ⊆ preTag m g j ∪ N) {a c : ℝ} (ha : a ≤ tagExponent d)
    (hs : birthBound a (startDepth g) + birthBound a (startDepth g) ≤
      birthBound c (startDepth g + 1))
    (hN : (W.random Q _).real (A ∩ N) ≤ (W.random Q _).real A * birthBound a (startDepth g)) :
    (W.random Q _).real (A ∩ F) ≤ (W.random Q _).real A * birthBound c (startDepth g + 1) := by
  have ht : (W.random Q _).real (A ∩ preTag m g j) ≤
      (W.random Q _).real A * birthBound a (startDepth g) := by
    apply prod_bound Q _ hA (tag_measurable _ _)
    intro z
    obtain ⟨S,hS,hseen⟩ := hu z
    refine (hr m hm j hj S hS _ hseen).trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
    unfold birthBound
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))))
  calc
    _ ≤ (W.random Q _).real ((A ∩ preTag m g j) ∪ (A ∩ N)) :=
      measureReal_mono (by rw [← inter_union_distrib_left]; exact inter_subset_inter_right _ hF)
    _ ≤ _ := (measureReal_union_le _ _).trans ((add_le_add ht hN).trans (by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hs measureReal_nonneg))

end Anderson.Split
