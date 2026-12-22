module

public import AndersonAC.MathImports

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
-- Modified to import only the Mathlib modules needed here.

/-! The finite part of the splitting argument in Lemma 2. At a binary
branch the two states carry arbitrary means and raw second moments.
The passage to an infinite product of random seeds is a separate problem. -/
noncomputable section
namespace Anderson.Posterior
open Set

def mix (q x y : ℝ) : ℝ := q * x + (1 - q) * y

def mixtureVariance (m₀ m₁ v₀ v₁ q : ℝ) :=
  mix q (v₀ + m₀ ^ 2) (v₁ + m₁ ^ 2) - (mix q m₀ m₁) ^ 2

theorem variance_formula (m₀ m₁ v₀ v₁ q : ℝ) :
    mixtureVariance m₀ m₁ v₀ v₁ q =
      mix q v₀ v₁ + q * (1-q) * (m₀-m₁)^2 := by
  unfold mixtureVariance mix
  ring

theorem barycentric {q l r : ℝ} (hl : l ≤ q) (hr : q ≤ r) :
    ∃ p ∈ Icc (0:ℝ) 1, mix p l r = q := by
  rcases (hl.trans hr).eq_or_lt with he | he
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by unfold mix; linarith⟩
  have hd := sub_pos.mpr he
  refine ⟨(r-q)/(r-l), ⟨div_nonneg (sub_nonneg.mpr hr) hd.le,
    (div_le_iff₀ hd).mpr (by linarith)⟩, ?_⟩
  unfold mix
  field_simp
  ring

/-- Each new state is at the target variance or is a pure child above
target. The equality for every x,y preserves every affine observable. -/
theorem split {m₀ m₁ v₀ v₁ q t : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (ht : t < mixtureVariance m₀ m₁ v₀ v₁ q) :
    let V := mixtureVariance m₀ m₁ v₀ v₁
    ∃ l r p : ℝ, l ∈ Icc 0 q ∧ r ∈ Icc q 1 ∧ p ∈ Icc 0 1 ∧
      (V l = t ∨ (l = 0 ∧ t < V l)) ∧ (V r = t ∨ (r = 1 ∧ t < V r)) ∧
      ∀ x y, mix p (mix l x y) (mix r x y) = mix q x y := by
  let V := mixtureVariance m₀ m₁ v₀ v₁
  have hc : Continuous V := by unfold V mixtureVariance mix; fun_prop
  have hl : ∃ l ∈ Icc 0 q, V l = t ∨ (l = 0 ∧ t < V l) := by
    rcases le_or_gt (V 0) t with h | h
    · obtain ⟨l, hl, he⟩ := intermediate_value_Icc hq.1 hc.continuousOn ⟨h, ht.le⟩
      exact ⟨l, hl, Or.inl he⟩
    · exact ⟨0, ⟨le_rfl, hq.1⟩, Or.inr ⟨rfl, h⟩⟩
  have hr : ∃ r ∈ Icc q 1, V r = t ∨ (r = 1 ∧ t < V r) := by
    rcases le_or_gt (V 1) t with h | h
    · obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hq.2 hc.continuousOn ⟨h, ht.le⟩
      exact ⟨r, hr, Or.inl he⟩
    · exact ⟨1, ⟨hq.2, le_rfl⟩, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨l, hlq, hlv⟩ := hl
  obtain ⟨r, hrq, hrv⟩ := hr
  obtain ⟨p, hp, he⟩ := barycentric hlq.2 hrq.1
  refine ⟨l, r, p, hlq, hrq, hp, hlv, hrv, ?_⟩
  intro x y
  rw [← he]
  unfold mix
  ring

/-- A finite mixture of posteriors, with parent mean m and variance s,
and all child variances s/4. -/
structure Step (ι : Type) [Fintype ι] (m s : ℝ) where
  p : ι → ℝ
  childMean : ι → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  first : ∑ i, p i * childMean i = m
  second : ∑ i, p i * (s / 4 + childMean i ^ 2) = s + m ^ 2

variable {ι : Type} [Fintype ι] {m s : ℝ}

theorem Step.drift (W : Step ι m s) : ∑ i, W.p i * (W.childMean i - m) = 0 := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, W.first, ← Finset.sum_mul, W.total, one_mul, sub_self]

theorem Step.variance (W : Step ι m s) :
    ∑ i, W.p i * (W.childMean i - m) ^ 2 = 3 * s / 4 := by
  have he (i : ι) : W.p i * (W.childMean i - m)^2 =
      W.p i * (s / 4 + W.childMean i ^ 2) - (W.p i * W.childMean i) * (2*m) +
        W.p i * (m^2 - s/4) := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, W.second,
    ← Finset.sum_mul, ← Finset.sum_mul, W.first, W.total]
  ring

/-- The deletion budget through depths 0,…,N-1 is bounded independently of N
by telescoping against 2/(j+1) - 2/(j+2). -/
theorem deletion_budget (n : ℕ) :
    (∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1)^2) ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : 1 / ((n : ℝ) + 1)^2 ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

end Anderson.Posterior
