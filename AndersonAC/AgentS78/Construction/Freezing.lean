module

public import AndersonAC.AgentS78.Construction.TrueSpace
public import AndersonAC.S2.RetainedMeasurable
public import AndersonAC.S2.Freshness

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
# Freezing a trial at a retained stopping time

By Lemma 2.2 (02-state.tex:170–219 and 08-history.tex:60–80), a trial can use
the product law for coordinates still unqueried at its start. The prestate
`X` is known at that time. Conditional on the retained history, we can thus
bound the failure probability with `X` fixed.

The bound `p` must be nonnegative. The theorem `freezing_proof` in
`FreezingProof.lean` proves `FreezingStatementNonneg` with that hypothesis.
The proof partitions the sample space by the countably many values of
`pattern ∘ X`. A monotone class argument reduces the calculation to cylinder
events, where `S2.conditional_freshness_ae_stopped` applies.
-/

open scoped BigOperators ENNReal
open MeasureTheory

noncomputable section
set_option autoImplicit false

namespace AndersonAC.AgentS78

open AndersonAC.S2

section Patterns
variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The retained filtration of an admissible query strategy, as a `Filtration`. -/
def retainedFiltration {M : ℕ → ℕ} {Q : ℕ → RandomSources ι M → Query ι}
    (hQ : ObeysQueryRules ι Q) :
    Filtration ℕ (inferInstance : MeasurableSpace (RandomSources ι M)) :=
  ⟨retained ι Q, retained_mono ι Q, retained_le ι hQ⟩

/-- Coordinates a trial may read: the true suffixes from `height i` on at `sites`,
the auxiliary signs `aux`, and the orders `orders`. -/
structure FreshPattern where
  sites : Finset ι
  height : ι → ℕ
  aux : Finset ℕ
  orders : Finset ℕ

instance : MeasurableSpace (FreshPattern ι) := ⊤

/-- The sign coordinates of a pattern. -/
def FreshPattern.signs {ι : Type} (π : FreshPattern ι) : Set (SignIndex ι) :=
  {z | ∃ i ∈ π.sites, ∃ k, π.height i ≤ k ∧ z = Sum.inl (i, k)} ∪
    {z | ∃ a ∈ π.aux, z = Sum.inr a}

/-- `A` is decided by the coordinates of the pattern only. -/
def DependsOnly {M : ℕ → ℕ} (π : FreshPattern ι) (A : Set (RandomSources ι M)) : Prop :=
  ∀ ω ω' : RandomSources ι M, (∀ z ∈ π.signs, ω.1 z = ω'.1 z) →
    (∀ o ∈ π.orders, ω.2 o = ω'.2 o) → (ω ∈ A ↔ ω' ∈ A)

/-- No coordinate of the pattern has been queried or exposed after `q` operations. -/
def UnqueriedAt {M : ℕ → ℕ} (Q : ℕ → RandomSources ι M → Query ι) (q : ℕ)
    (π : FreshPattern ι) (ω : RandomSources ι M) : Prop :=
  (∀ z ∈ π.signs, z ∉ queriedSigns ι Q q ω) ∧ ∀ o ∈ π.orders, orderCount ι Q q ω o = 0

end Patterns

/-- **trial freezing (contract).** Freezing a trial at an a.s. finite retained stopping time. -/
def FreezingStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ → ℕ) (Q : ℕ → RandomSources ι M → Query ι)
    (hQ : ObeysQueryRules ι Q) (τ : RandomSources ι M → WithTop ℕ)
    (hτ : IsStoppingTime (retainedFiltration ι hQ) τ)
    (_hfin : ∀ᵐ ω ∂sourcesLaw ι M, τ ω ≠ ⊤)
    (S : Type) [MeasurableSpace S] (X : RandomSources ι M → S)
    (_hX : Measurable[hτ.measurableSpace] X)
    (pattern : S → FreshPattern ι) (_hpat : Measurable pattern)
    (A : S → Set (RandomSources ι M))
    (_hA : MeasurableSet {p : S × RandomSources ι M | p.2 ∈ A p.1})
    (_hloc : ∀ x, DependsOnly ι (pattern x) (A x))
    (_hfresh : ∀ᵐ ω ∂sourcesLaw ι M, UnqueriedAt ι Q ((τ ω).untopD 0) (pattern (X ω)) ω)
    (good : Set S) (_hgood : ∀ᵐ ω ∂sourcesLaw ι M, X ω ∈ good)
    (p : ℝ) (_hp : ∀ x ∈ good, sourcesLaw ι M (A x) ≤ ENNReal.ofReal p),
    ∀ᵐ ω ∂sourcesLaw ι M,
      (sourcesLaw ι M)[{ω' | ω' ∈ A (X ω')}.indicator (fun _ => (1 : ℝ)) |
        hτ.measurableSpace] ω ≤ p

end AndersonAC.AgentS78
