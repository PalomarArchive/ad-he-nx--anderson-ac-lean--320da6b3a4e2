module

public import General.RawCover

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Termination of repeated jobs by successive conditioning. This uses
neither independence of the trials nor a bound on the number of retries. -/
noncomputable section
namespace Anderson.Retry
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def waiting (A : Set Ω) (F : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => A
  | n+1 => waiting A F n ∩ F n

theorem waiting_iff {A : Set Ω} {F : ℕ → Set Ω} (n : ℕ) {ω : Ω} :
    ω ∈ waiting A F n ↔ ω ∈ A ∧ ∀ k < n, ω ∈ F k := by
  induction n with
  | zero => simp [waiting]
  | succ n ih =>
    rw [waiting,mem_inter_iff,ih,Nat.forall_lt_succ_right,and_assoc]

theorem tail {p : ℝ} (hp : 0 ≤ p) {A : Set Ω} {F : ℕ → Set Ω}
    (h : ∀ n, μ.real (waiting A F n ∩ F n) ≤ μ.real (waiting A F n) * p)
    (n : ℕ) : μ.real (waiting A F n) ≤ μ.real A * p^n := by
  induction n with
  | zero => simp [waiting]
  | succ n ih =>
    rw [waiting,pow_succ,← mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_right ih hp)

theorem succeeds {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) {A : Set Ω} {F : ℕ → Set Ω}
    (h : ∀ n, μ.real (waiting A F n ∩ F n) ≤ μ.real (waiting A F n) * p) :
    ∀ᵐ ω ∂μ, ω ∈ A → ∃ n, ω ∉ F n ∧ ∀ k < n, ω ∈ F k := by
  classical
  have he : μ (⋂ n, waiting A F n) = 0 := by
    refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm ?_ measureReal_nonneg)
    have ht : Tendsto (fun n : ℕ => μ.real A * p^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp hp').const_mul (μ.real A)
    exact ge_of_tendsto ht (Eventually.of_forall fun n =>
      (measureReal_mono (iInter_subset (waiting A F) n)).trans (tail hp h n))
  have hn : ∀ᵐ ω ∂μ, ω ∉ ⋂ n, waiting A F n := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_mem_eq] using he
  filter_upwards [hn] with ω hw hω
  have hs : ∃ n, ω ∉ F n := by
    by_contra! hbad
    exact hw (mem_iInter.mpr fun n => (waiting_iff n).mpr ⟨hω,fun k _ => hbad k⟩)
  exact ⟨Nat.find hs,Nat.find_spec hs,fun k hk => not_not.mp (Nat.find_min hs hk)⟩

end Anderson.Retry
