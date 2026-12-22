module

import General
open MeasureTheory

example : Anderson.TUP0035 := Anderson.tup0035
example : AndersonChallenge.WeakDisorder := Anderson.weak_disorder
example {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) : Anderson.RawPropositionFive e₂ :=
  Anderson.raw_proposition_five he

-- Theorem 1. The threshold may depend on the site law.
example {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) :
    ∀ d : ℕ, 3 ≤ d → ∀ P : Anderson.Law, ∃ c : ℝ, 0 < c ∧
      ∀ g : ℝ, 0 < g → g < c → ∀ᵐ ω ∂P.iid d,
        Anderson.Band (Anderson.H P g ω)
          (Anderson.leftEdge d e₂ + g * P.mean)
          (Anderson.rightEdge d e₂ + g * P.mean) := Anderson.ac_interval he

-- Proposition 5. For a fixed coupling the same certificate bounds work
-- at every energy. Convergence of the probabilities is pointwise in E.
open Filter Topology in
example {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) :
    ∀ d : ℕ, 3 ≤ d → ∀ P : Anderson.Law, P.mean = 0 → P.variance = 1 →
      ∃ c ∈ Set.Ioc (0:ℝ) (1/2), ∀ g : ℝ, 0 < g → g < c →
        ∃ b : AndersonAC.S9.CertificateBounds, ∀ E ∈ OAI.Anderson.energyWindow d e₂,
          Tendsto (Anderson.Raw.probability true P d g E b) atTop (𝓝 1) :=
  Anderson.raw_proposition_five he

#check Anderson.tup0035
#check Anderson.ac_interval
#check Anderson.weak_disorder
#check Anderson.raw_proposition_five
#check Anderson.raw_eventual_half
#check Anderson.Raw.measurable_event
#check Anderson.H_ae_formula
#print axioms Anderson.tup0035
#print axioms Anderson.weak_disorder
#print axioms Anderson.ac_interval
#print axioms Anderson.proposition_five
#print axioms Anderson.raw_proposition_five
#print axioms Anderson.raw_eventual_half
#print axioms Anderson.Raw.measurable_event
#print axioms Anderson.tup0035_via_raw
#print axioms Anderson.H_ae_formula
#print AndersonChallenge.WeakDisorder
#print AndersonChallenge.IsAndersonOperator
#print AndersonChallenge.IsSpectralMeasure
#print Anderson.Raw.Version
#print Anderson.Raw.probability
#print Anderson.Raw.periodic
#print Anderson.Raw.hopping
#print AndersonAC.S9.CertificateBounds
#print AndersonAC.S9.matrixCertificate
#print OAI.Anderson.energyWindow
#print OAI.Anderson.sideLength
#print Anderson.height
#print OAI.Anderson.higherDimWindow
#print Anderson.startDepth
#print Anderson.leftEdge
#print Anderson.rightEdge

-- Corollary 6. Check the quantifier order against the interval statement
-- itself and the formulation with an arbitrary iid realization.
example {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) :
    AndersonChallenge.UniformWeakDisorder e₂ := Anderson.uniform_weak_disorder he
example {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) :
    ∀ d : ℕ, 3 ≤ d → ∀ R B : ℝ, 0 < R → 0 < B →
      ∃ c : ℝ, 0 < c ∧ ∀ P : Anderson.Law, P.R ≤ R → P.B ≤ B →
        ∀ g : ℝ, 0 < g → g < c → ∀ᵐ ω ∂P.iid d,
          Anderson.Band (Anderson.H P g ω)
            (Anderson.leftEdge d e₂ + g * P.mean)
            (Anderson.rightEdge d e₂ + g * P.mean) := Anderson.corollary_six he

#check Anderson.uniform_five
#check Anderson.corollary_six
#check Anderson.uniform_weak_disorder
#print axioms Anderson.uniform_five
#print axioms Anderson.corollary_six
#print axioms Anderson.uniform_weak_disorder
#print Anderson.UniformFive
#print Anderson.CorollarySix
#print AndersonChallenge.UniformWeakDisorder

-- The specialization R = B = 1 in the last sentence of Corollary 6.
example {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Anderson.Law, P.R ≤ 1 → P.B ≤ 1 →
      ∀ g : ℝ, 0 < g → g < c → ∀ᵐ ω ∂P.iid d,
        Anderson.Band (Anderson.H P g ω)
          (Anderson.leftEdge d e₂ + g * P.mean)
          (Anderson.rightEdge d e₂ + g * P.mean) :=
  Anderson.corollary_six he d hd 1 1 one_pos one_pos
