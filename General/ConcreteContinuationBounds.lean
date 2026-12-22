module

public import General.ConcreteContinuationSupport

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Uniform conversion of the two parts of one successful clearing,
with the numerical exponents appearing in the assembly input. -/
noncomputable section
namespace Anderson.Sweep.HeatChange
open Matrix AndersonAC AndersonAC.S6
open scoped Matrix Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {t c C C' : ℝ} {M M' : Matrix I I ℂ}

def Bounds (C t : ℝ) (M : Matrix I I ℂ) : Prop :=
  (∀ i j, ‖M i j‖ ≤ C * Real.sqrt t * t ^ (0.42 * S78.delta)) ∧
  (∀ i, S78.rowTwo M i ≤ C * t ^ (0.25 * S78.delta)) ∧
  S78.frobeniusSq M ≤ C * t ^ (-1 - 0.47 * S78.delta)

private theorem add_sq (z w : ℂ) : ‖z+w‖^2 ≤ 2*(‖z‖^2 + ‖w‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

omit [DecidableEq I] in
theorem Bounds.add (h : Bounds C t M) (h' : Bounds C' t M') (ht : 0 < t)
    (hc : 0 ≤ C) (hc' : 0 ≤ C') : Bounds (2*(C+C')) t (M+M') := by
  have hr (i : I) : S78.rowTwo (M+M') i ≤ 2*(S78.rowTwo M i + S78.rowTwo M' i) := by
    unfold S78.rowTwo
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => add_sq _ _
  refine ⟨?_,?_,?_⟩
  · intro i j
    refine (norm_add_le _ _).trans ((add_le_add (h.1 i j) (h'.1 i j)).trans ?_)
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht.le _)
  · intro i
    exact (hr i).trans ((mul_le_mul_of_nonneg_left (add_le_add (h.2.1 i) (h'.2.1 i))
      (by norm_num : (0:ℝ) ≤ 2)).trans (by apply le_of_eq; ring))
  · unfold S78.frobeniusSq
    refine (Finset.sum_le_sum fun i _ => hr i).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add h.2.2 h'.2.2)
      (by norm_num : (0:ℝ) ≤ 2)).trans (by apply le_of_eq; ring)

omit [DecidableEq I] in
private theorem sum_embed {V : Type} [Fintype V] [DecidableEq V] (f : I→V)
    (hf : Function.Injective f) (g : V→ℝ) (hz : ∀j∉Set.range f, g j=0) :
    (∑ i, g (f i)) = ∑ j, g j := by
  calc
    _ = ∑ j ∈ Finset.univ.image f, g j := (Finset.sum_image hf.injOn).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hz j (by simpa using hj))

omit [DecidableEq I] in
theorem Bounds.pad (h : Bounds C t M) (ht : 0 < t) (hC : 0 ≤ C)
    {V : Type} [Fintype V] [DecidableEq V] (f : I → V) (hf : Function.Injective f)
    (N : Matrix V V ℂ) (he : N.submatrix f f = M)
    (hz : ∀ i j, (∀ a, f a ≠ i) ∨ (∀ a, f a ≠ j) → N i j = 0) : Bounds C t N := by
  have hrow (x : I) : S78.rowTwo N (f x) = S78.rowTwo M x := by
    unfold S78.rowTwo
    rw [← he]
    exact (sum_embed f hf (fun j => ‖N (f x) j‖ ^2)
      (fun j hj => by simp [hz _ j (Or.inr (fun a ha => hj ⟨a,ha⟩))])).symm
  have hrow0 (i : V) (hi : i ∉ Set.range f) : S78.rowTwo N i = 0 := by
    exact Finset.sum_eq_zero fun j _ => by simp [hz i j (Or.inl (fun a ha => hi ⟨a,ha⟩))]
  refine ⟨?_,?_,?_⟩
  · intro i j
    by_cases hi : i ∈ Set.range f
    · by_cases hj : j ∈ Set.range f
      · obtain ⟨x,rfl⟩ := hi
        obtain ⟨y,rfl⟩ := hj
        have hh := h.1 x y
        rw [← he] at hh
        exact hh
      · rw [hz i j (Or.inr (fun a ha => hj ⟨a,ha⟩)),norm_zero]
        positivity
    · rw [hz i j (Or.inl (fun a ha => hi ⟨a,ha⟩)),norm_zero]
      positivity
  · intro i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨x,rfl⟩ := hi
      rw [hrow]
      exact h.2.1 _
    · rw [hrow0 i hi]
      positivity
  · unfold S78.frobeniusSq
    rw [← sum_embed f hf (S78.rowTwo N) hrow0]
    simp_rw [hrow]
    exact h.2.2

theorem heat_bounds {g hg : Matrix I I ℂ} (ht : 0 < t) (h : BudgetsHold t g hg)
    (A : Finset I) : Bounds 1 t (scaledInverse t (cut A (hg-g))) := by
  have hu (i j : I) : ‖scaledInverse t (cut A (hg-g)) i j‖ ≤ ‖scaledInverse t (hg-g) i j‖ := by
    simp only [scaledInverse,Matrix.smul_apply,smul_eq_mul,cut]
    split_ifs
    · exact le_rfl
    · simp; positivity
  have hr (i : I) : sqRow (scaledInverse t (cut A (hg-g))) i ≤ sqRow (scaledInverse t (hg-g)) i :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hu i j) _
  refine ⟨?_,?_,?_⟩
  · intro i j
    refine (hu i j).trans ?_
    have he := h.1 i j
    rw [show entryBudget t = t ^ (0.42*S78.delta) by norm_num [entryBudget,S6.delta,S78.delta]] at he
    rw [scaledInverse,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),one_mul]
    exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
  · intro i
    exact (hr i).trans ((h.2.1 i).trans_eq (by norm_num [rowBudget,S6.delta,S78.delta]))
  · refine (show hsSq (scaledInverse t (cut A (hg-g))) ≤ hsSq (scaledInverse t (hg-g)) from
      Finset.sum_le_sum fun i _ => hr i).trans (h.2.2.trans ?_)
    unfold frobeniusBudget heatLimit
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg ht.le _))
      (Real.rpow_nonneg ht.le _)).trans ?_
    rw [← Real.rpow_add ht,one_mul]
    exact le_of_eq (by congr 1; norm_num [S6.eh,S6.delta,S78.delta])

end Anderson.Sweep.HeatChange
