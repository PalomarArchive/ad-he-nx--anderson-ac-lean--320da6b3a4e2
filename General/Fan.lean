module

public import General.Tree
public import General.Geometry

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Flatten the constructive finite variance splitting tree. -/
noncomputable section
namespace Anderson.Posterior
open MeasureTheory Set Pruning
open scoped ENNReal

/-- All terminal states and their selection probabilities. No upper
bound on the number of children is needed. -/
structure Fan (Q : Law) (ok : Law → Prop) where
  ι : Type
  [fin : Fintype ι]
  prob : ι → ℝ
  law : ι → Law
  nonneg : ∀ i, 0 ≤ prob i
  good : ∀ i, ok (law i)
  total : ∑ i, prob i = 1
  events : ∀ S : Set ℝ, Q.μ.real S = ∑ i, prob i * (law i).μ.real S
  integrals : ∀ f : ℝ → ℝ, Continuous f →
    (∫ x, f x ∂Q.μ) = ∑ i, prob i * ∫ x, f x ∂(law i).μ

attribute [instance] Fan.fin

variable {Q X Y : Law} {ok : Law → Prop}

def Fan.single (h : ok Q) : Fan Q ok where
  ι := Unit
  fin := inferInstance
  prob _ := 1
  law _ := Q
  nonneg _ := zero_le_one
  good _ := h
  total := by simp
  events S := by simp
  integrals f _ := by simp

def Fan.pair (A : Fan X ok) (B : Fan Y ok)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hm : Q.μ = combine p X.μ Y.μ) : Fan Q ok where
  ι := A.ι ⊕ B.ι
  fin := inferInstance
  prob := Sum.elim (fun i => p * A.prob i) (fun j => (1-p) * B.prob j)
  law := Sum.elim A.law B.law
  nonneg := by
    rintro (i | j)
    · exact mul_nonneg hp.1 (A.nonneg i)
    · exact mul_nonneg (sub_nonneg.mpr hp.2) (B.nonneg j)
  good := by
    rintro (i | j)
    · exact A.good i
    · exact B.good j
  total := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      A.total, B.total, mul_one]
    ring
  events S := by
    rw [hm, combine_real hp, A.events, B.events]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mix, mul_assoc, ← Finset.mul_sum]
  integrals f hf := by
    rw [hm, combine_integral hp X Y hf, A.integrals f hf, B.integrals f hf]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mix, mul_assoc, ← Finset.mul_sum]

theorem Tree.flatten (h : Tree ok Q) : Nonempty (Fan Q ok) := by
  induction h with
  | leaf hh => exact ⟨Fan.single hh⟩
  | branch _ hp hm _ _ ihL ihR =>
    obtain ⟨A⟩ := ihL
    obtain ⟨B⟩ := ihR
    exact ⟨A.pair B hp hm⟩

theorem Fan.measure_eq (A : Fan Q ok) :
    Q.μ = ∑ i, ENNReal.ofReal (A.prob i) • (A.law i).μ := by
  ext S hS
  have he := congrArg ENNReal.ofReal (A.events S)
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (A.nonneg i) measureReal_nonneg)] at he
  rw [he, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (A.nonneg i), Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    Measure.smul_apply, smul_eq_mul]

theorem Fan.first (A : Fan Q ok) : ∑ i, A.prob i * (A.law i).mean = Q.mean :=
  (A.integrals (fun x => x) continuous_id).symm

theorem Fan.second (A : Fan Q ok) :
    ∑ i, A.prob i * ((A.law i).variance + (A.law i).mean ^ 2) = Q.variance + Q.mean ^ 2 := by
  simp_rw [← Law.raw_second]
  exact (A.integrals (fun x => x^2) (continuous_id.pow 2)).symm

def Fan.step (A : Fan Q ok) (hv : ∀ X, ok X → X.variance = Q.variance / 4) :
    Step A.ι Q.mean Q.variance where
  p := A.prob
  childMean i := (A.law i).mean
  nonneg := A.nonneg
  total := A.total
  first := A.first
  second := by
    have h := A.second
    have he (i : A.ι) := hv _ (A.good i)
    simp_rw [he] at h
    exact h

theorem Fan.centered (A : Fan Q ok) (hv : ∀ X, ok X → X.variance = Q.variance / 4) :
    ∑ i, A.prob i * ((A.law i).mean - Q.mean) = 0 :=
  (A.step hv).drift

theorem Fan.increment_sq (A : Fan Q ok) (hv : ∀ X, ok X → X.variance = Q.variance / 4) :
    ∑ i, A.prob i * ((A.law i).mean - Q.mean)^2 = 3*Q.variance/4 :=
  (A.step hv).variance

end Anderson.Posterior
