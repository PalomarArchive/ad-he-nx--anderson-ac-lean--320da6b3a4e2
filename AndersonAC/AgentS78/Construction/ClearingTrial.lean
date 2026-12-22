module

public import AndersonAC.AgentS78.Construction.Record
public import AndersonAC.AgentS78.Construction.TrueSpace
public import AndersonAC.S6.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
# First clearing trial for an eligible component

For a fixed entering record, run the stopped trial of §6 on the active sites,
keeping the damping `r` fixed and using the committed inverse as `g₀`.
At a heat pivot `p` the trial reveals the remaining binary digits from
`prefixLength p` onwards, with coupling `scaleCoupling n₀ u`.
See 07-assembly.tex:18–34, 06-clearing.tex:757–857 and 02-state.tex:96–103.

For an eligible component `B` satisfying the separation hypothesis,
`ClearingTrialStatement` requires each pivot to be a coupled site within
`inspectionRadius j / 2` of `B`. It bounds the failure probability under
`sourcesLaw` by `birthBound c j`. The query history starts at the trivial
σ-algebra since the entering record is fixed.
-/

open MeasureTheory

noncomputable section
set_option autoImplicit false

namespace AndersonAC.AgentS78

open AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw)

variable {d m : ℕ}

/-- The whole true residual of site `y` from height `h`, with coupling `λ`. -/
def trueResidual {M : ℕ → ℕ} (lam : ℝ) (ω : RandomSources (Torus d m) M) (y : Torus d m)
    (h : ℕ) : ℝ :=
  AndersonAC.S2.binarySuffix lam h (trueDigits ω y)

/-- The active sites of a committed record (the index type of the §6 trial). -/
abbrev ActiveSite (x : RunRecord d m) := {i // i ∈ x.endpoint.active}

/-- The frozen initial inverse of the trial: the committed inverse on the active sites. -/
def trialG0 (x : RunRecord d m) : Matrix (ActiveSite x) (ActiveSite x) ℂ :=
  x.endpoint.g.submatrix Subtype.val Subtype.val

/-- **clearing trial bound (contract).** The clearing first-trial bound and pivot locality on good
entering records. `good n₀ u E j` is the clearing trial bound module's deterministic hypothesis set. -/
def ClearingTrialStatement (d : ℕ)
    (good : ∀ {m : ℕ}, ℕ → ℝ → ℝ → ℕ → Set (RunRecord d m)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n₀ m : ℕ, N ≤ n₀ → 4 * n₀ ≤ m →
    ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 → ∀ E : ℝ, ∀ j : ℕ, n₀ < j → clearingScheduled j m →
    ∀ (M : ℕ → ℕ) (x : RunRecord d m), x ∈ good n₀ u E j →
    ∀ B : Finset (ActiveSite x), B.Nonempty → B.map (Function.Embedding.subtype _) ∈ x.components →
      eligibleCore d B (stageScale u j m) →
      (∀ z ∈ x.pending, z ∉ B.map (Function.Embedding.subtype _) →
        ∀ y ∈ B.map (Function.Embedding.subtype _),
          separationRadius j - inspectionRadius j / 2 < physicalDistance d m z y) →
    ∀ (order : ActiveSite x ≃ Fin (Fintype.card (ActiveSite x)))
      (q : AndersonAC.S6.StoppedTrial (Ω := RandomSources (Torus d m) M) B (stageScale u j m)
        (fun _ i => x.r i) (fun _ => trialG0 x) order),
      (∀ k, q.history k = AndersonAC.S6.queryHistory ⊥ q.pivot q.residual k) →
      (∀ k ω, k < q.stop ω → q.residual k ω =
        trueResidual (OAI.Anderson.scaleCoupling n₀ u) ω (q.pivot k ω)
          (x.prefixLength (q.pivot k ω))) →
      (∀ k ω, k < q.stop ω → (q.pivot k ω).val ∉ x.pending ∧
        ∃ y ∈ B, physicalDistance d m (q.pivot k ω).val y.val ≤ inspectionRadius j / 2) ∧
      sourcesLaw (Torus d m) M {ω | q.outcome ω = AndersonAC.S6.TrialOutcome.fail} ≤
        ENNReal.ofReal (birthBound c j)

end AndersonAC.AgentS78
