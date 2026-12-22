module

-- Adapted for this comparison from Yao Xu’s Anderson operator and spectral
-- measure definitions and OpenAI’s finite-volume certificates (Apache 2.0).
-- The source revisions and changes are listed in THIRD_PARTY.md and PORTING.md.

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Note
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Restrict
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Transfer
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.LDL
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.MeanValue
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Disintegration.Basic
public import Mathlib.Probability.Kernel.Disintegration.CDFToKernel
public import Mathlib.Probability.Kernel.Disintegration.CondCDF
public import Mathlib.Probability.Kernel.Disintegration.Density
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Random Schrödinger operators and the existence of absolutely continuous spectrum in the Anderson model

The comparison uses arbitrary independent realizations of a real site law.
The coordinate identity uses positive hopping. In the spectral conclusions
the interval is translated by the coupling times the mean, and the event
of probability one may depend on the law and the fixed coupling.

The finite-volume statements use the real site variables, an even periodic
side length for m ≥ 1 and a single tuple of bounds for the whole energy
window. The probability tends to one at each fixed energy as the volume grows.

The six statements cover Theorem 1, Proposition 5 and Corollary 6 of the
[preprint](https://zenodo.org/records/25510154).
-/

@[expose] public section
noncomputable section

namespace AndersonChallenge
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- `T` is the Anderson operator with positive nearest-neighbour hopping and potential `V` (Simon, Example 2.1). -/
def IsAndersonOperator {d : ℕ} (V : (Fin d → ℤ) → ℝ) (T : lp (fun _ : Fin d → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ => ℂ) 2) : Prop :=
  ∀ (u : lp (fun _ : Fin d → ℤ => ℂ) 2) (n : Fin d → ℤ),
    T u n = (∑ i : Fin d, (u (n + Pi.single i 1) + u (n - Pi.single i 1))) + (V n : ℂ) * u n

/-- `μ` is the spectral measure of the vector `v` for `T`: a finite Borel measure on ℝ whose moments are
`⟪v, Tⁿ v⟫`. For a bounded self-adjoint `T` such a measure exists and is unique (its moments grow at most
geometrically, so it is determinate). -/
def IsSpectralMeasure {d : ℕ} (T : lp (fun _ : Fin d → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ => ℂ) 2) (v : lp (fun _ : Fin d → ℤ => ℂ) 2)
    (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k) μ ∧
    ∫ t, t ^ k ∂μ = (inner ℂ v ((T ^ k) v)).re

-- Lean reuses auxiliary proofs within a file. Clear only that naming cache
-- at the original module boundaries so the generated proof names agree.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- The probability-one event is allowed to depend on the coupling.
Each operator that realizes the coordinate formula has a nonzero
absolutely continuous vector and an interval of pure AC spectrum.
Moments characterize the scalar spectral measures. -/
def WeakDisorder : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    (∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂μ, x ∈ K) →
    (∃ f : ℝ → ℝ≥0∞, μ = volume.withDensity f ∧
      ∃ B : ℝ, ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal B) →
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℝ, 0 < g → g < c →
      ∃ a b : ℝ, a < b ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
          (V : (Fin d → ℤ) → Ω → ℝ), (∀ n, Measurable (V n)) → iIndepFun V ρ →
          (∀ n, ρ.map (V n) = μ) →
          ∀ᵐ ω ∂ρ, (∃ T, IsAndersonOperator (fun n => g * V n ω) T) ∧
            ∀ T, IsAndersonOperator (fun n => g * V n ω) T →
              IsSelfAdjoint T ∧
              (∀ E ∈ Ioo a b, (E : ℂ) ∈ spectrum ℂ T) ∧
              (∀ v, ∃! ν, IsSpectralMeasure T v ν) ∧
              (∀ v ν, IsSpectralMeasure T v ν → ν.restrict (Ioo a b) ≪ volume) ∧
              (∃ v, v ≠ 0 ∧ ∃ ν, IsSpectralMeasure T v ν ∧ ν ≪ volume) ∧
              (∃ ν, IsSpectralMeasure T (lp.single 2 0 1) ν ∧
                ∀ l r : ℝ, l < r → Ioo l r ⊆ Ioo a b → 0 < ν (Ioo l r))

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- The two bounds on the law suffice to select the threshold. Neither a
density representative nor a support radius is used to define the operator.
The endpoints include the energy shift from the mean. -/
def UniformWeakDisorder (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ R B : ℝ, 0 < R → 0 < B →
    ∃ c : ℝ, 0 < c ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        (∀ᵐ x ∂μ, x ∈ Icc (-R) R) →
        (∃ f : ℝ → ℝ≥0∞, μ = volume.withDensity f ∧
          ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal B) →
        ∀ g : ℝ, 0 < g → g < c →
          let shift := g * ∫ s, s ∂μ
          let a := (if d = 3 then -6 + e₂ / 2 else -2 * (d : ℝ) + 1 / 200) + shift
          let b := (if d = 3 then -6 + e₂ else -2 * (d : ℝ) + 1 / 100) + shift
          a < b ∧
            ∀ (Ω : Type*) [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
              (V : (Fin d → ℤ) → Ω → ℝ), (∀ n, Measurable (V n)) → iIndepFun V ρ →
              (∀ n, ρ.map (V n) = μ) →
              ∀ᵐ ω ∂ρ, (∃ T, IsAndersonOperator (fun n => g * V n ω) T) ∧
                ∀ T, IsAndersonOperator (fun n => g * V n ω) T →
                  IsSelfAdjoint T ∧
                  (∀ E ∈ Ioo a b, (E : ℂ) ∈ spectrum ℂ T) ∧
                  (∀ v, ∃! ν, IsSpectralMeasure T v ν) ∧
                  (∀ v ν, IsSpectralMeasure T v ν → ν.restrict (Ioo a b) ≪ volume) ∧
                  (∃ v, v ≠ 0 ∧ ∃ ν, IsSpectralMeasure T v ν ∧ ν ≪ volume) ∧
                  (∃ ν, IsSpectralMeasure T (lp.single 2 0 1) ν ∧
                    ∀ l r : ℝ, l < r → Ioo l r ⊆ Ioo a b → 0 < ν (Ioo l r))

end AndersonChallenge

namespace Anderson
open MeasureTheory
open scoped ENNReal

/-- A probability law supported almost surely in [-R,R], dominated by
B times Lebesgue measure. The recorded R and B need not be optimal. -/
structure Law where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  R : ℝ
  Rpos : 0 < R
  support : ∀ᵐ s ∂μ, |s| ≤ R
  B : ℝ
  Bpos : 0 < B
  density : μ ≤ ENNReal.ofReal B • (volume : Measure ℝ)

attribute [instance] Law.prob

/-- The mean of the unscaled site variable. -/
def Law.mean (P : Law) : ℝ := ∫ s, s ∂P.μ

/-- Centered second moment of the site law. -/
def Law.variance (P : Law) : ℝ := ∫ x, (x - P.mean) ^ 2 ∂P.μ

/-- The initial depth at coupling g. -/
def startDepth (g : ℝ) : ℕ := ⌊Real.log ((g ^ 2)⁻¹) / Real.log 4⌋₊

/-- The imaginary regularization height at finite scale m. -/
def height (g : ℝ) (m : ℕ) : ℝ :=
  (g ^ 2 * (4 : ℝ) ^ startDepth g) / (4 : ℝ) ^ m

end Anderson

namespace OAI.Anderson
open MeasureTheory
open scoped ENNReal

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- The original one-site space for uniform disorder. -/
abbrev SingleSite := Set.Icc (-1 : ℝ) 1

instance singleSiteMeasureSpace : MeasureSpace SingleSite := Measure.Subtype.measureSpace

/-- The reference probability measure on the interval [-1,1] from OpenAI's
certificate development. The law in Proposition 5 is allowed to vary. -/
def uniformSite : Measure SingleSite := (2 : ℝ≥0∞)⁻¹ • volume

/-- Energy window in dimensions at least four. -/
def higherDimWindow (d : ℕ) : Set ℝ :=
  Set.Ioo (-2 * (d : ℝ) + 1 / 200) (-2 * (d : ℝ) + 1 / 100)

/-- Untranslated window for standardized laws in all dimensions d ≥ 3. -/
def energyWindow (d : ℕ) (e₂ : ℝ) : Set ℝ :=
  if d = 3 then Set.Ioo (-6 + e₂ / 2) (-6 + e₂) else higherDimWindow d

/-- The periodic side length at scale m. -/
def sideLength (m : ℕ) : ℕ := 4 ^ (20 * m)

instance sideLength_neZero (m : ℕ) : NeZero (sideLength m) :=
  ⟨pow_ne_zero _ (by norm_num)⟩

/-- The finite periodic lattice, with d coordinates. -/
abbrev Torus (d m : ℕ) := Fin d → ZMod (sideLength m)

/-- Positive coordinate direction in the periodic lattice. -/
def torusBasisVector {d m : ℕ} (j : Fin d) : Torus d m := Pi.single j 1

end OAI.Anderson

namespace AndersonAC.S9

/-- Bounds for the diagonal perturbation and imaginary diagonal of the inverse. -/
structure CertificateBounds where
  B : ℝ
  pMin : ℝ
  pMax : ℝ
  qMin : ℝ
  B_nonneg : 0 ≤ B
  pMin_pos : 0 < pMin
  pMin_le_pMax : pMin ≤ pMax
  qMin_pos : 0 < qMin

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At least half the sites are active. A diagonal complex perturbation on
these sites admits a two-sided inverse with the specified lower bound. -/
def matrixCertificate (H : Matrix n n ℂ) (E η : ℝ) (b : CertificateBounds) : Prop :=
  ∃ (A : Finset n) (r : n → ℂ) (G : Matrix n n ℂ),
    Fintype.card n ≤ 2 * A.card ∧
    (∀ i ∈ A, ‖r i‖ ≤ b.B ∧ b.pMin ≤ (r i).im ∧ (r i).im ≤ b.pMax) ∧
    (H - (E : ℂ) • 1 - (η : ℂ) • Matrix.diagonal (fun i => if i ∈ A then r i else 0)) * G = 1 ∧
    G * (H - (E : ℂ) • 1 - (η : ℂ) • Matrix.diagonal (fun i => if i ∈ A then r i else 0)) = 1 ∧
    (∀ i ∈ A, b.qMin ≤ (G i i).im)

end AndersonAC.S9

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace Anderson.Raw
open MeasureTheory Set OAI.Anderson AndersonAC Filter Topology
open scoped ENNReal Classical
variable {d m : ℕ}

/-- Adjacency matrix with both lattice directions counted for every axis. -/
def hopping (x y : Torus d m) : ℂ :=
  ∑ j : Fin d, ((if y = x + torusBasisVector j then (1 : ℂ) else 0) +
                (if y = x - torusBasisVector j then (1 : ℂ) else 0))

/-- The diagonal uses the given real coordinates with no clipping or change of scale. -/
def periodic (positive : Bool) (g : ℝ) (ω : Torus d m → ℝ) :
    Matrix (Torus d m) (Torus d m) ℂ :=
  fun x y => (if positive then hopping x y else -hopping x y) +
    if x = y then ((g * ω x : ℝ) : ℂ) else 0

/-- Probability of the certificate under independent site variables of law P. -/
def probability (positive : Bool) (P : Law) (d : ℕ) (g E : ℝ)
    (b : S9.CertificateBounds) (m : ℕ) : ℝ :=
  (Measure.pi (fun _ : Torus d m => P.μ)).real
    {ω | S9.matrixCertificate (periodic positive g ω) E (height g m) b}

/-- One fixed threshold before the energy window and a single tuple
of certificate bounds valid on the whole window. -/
def Version (positive : Bool) (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
    ∃ c ∈ Ioc (0:ℝ) (1/2), ∀ g : ℝ, 0 < g → g < c →
      ∃ b : S9.CertificateBounds, ∀ E ∈ energyWindow d e₂,
        Tendsto (probability positive P d g E b) atTop (𝓝 1)

end Anderson.Raw

namespace Anderson
/-- Proposition 5 with positive nearest-neighbour hopping. -/
abbrev RawPropositionFive := Raw.Version true
end Anderson

namespace AndersonPalomar
open MeasureTheory ProbabilityTheory Set Filter Topology
open AndersonChallenge Anderson OAI.Anderson AndersonAC
open scoped ENNReal Classical

/-- Theorem 1 for a fixed compactly supported law with bounded density.
The support and density bounds may depend on the law. -/
theorem translated_interval {e₂ : ℝ} (he : e₂ ∈ Ioo (0 : ℝ) (1 / 100))
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∃ R : ℝ, 0 < R ∧ ∀ᵐ x ∂μ, x ∈ Icc (-R) R)
    (hb : ∃ B : ℝ, 0 < B ∧ ∃ f : ℝ → ℝ≥0∞, μ = volume.withDensity f ∧
      ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal B) :
    ∃ c : ℝ, 0 < c ∧
    ∀ g : ℝ, 0 < g → g < c →
      let shift := g * ∫ s, s ∂μ
      let a := (if d = 3 then -6 + e₂ / 2 else -2 * (d : ℝ) + 1 / 200) + shift
      let b := (if d = 3 then -6 + e₂ else -2 * (d : ℝ) + 1 / 100) + shift
      a < b ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
          (V : (Fin d → ℤ) → Ω → ℝ), (∀ n, Measurable (V n)) → iIndepFun V ρ →
          (∀ n, ρ.map (V n) = μ) →
          ∀ᵐ ω ∂ρ, (∃ T, IsAndersonOperator (fun n => g * V n ω) T) ∧
            ∀ T, IsAndersonOperator (fun n => g * V n ω) T →
              IsSelfAdjoint T ∧
              (∀ E ∈ Ioo a b, (E : ℂ) ∈ spectrum ℂ T) ∧
              (∀ v, ∃! ν, IsSpectralMeasure T v ν) ∧
              (∀ v ν, IsSpectralMeasure T v ν → ν.restrict (Ioo a b) ≪ volume) ∧
              (∃ v, v ≠ 0 ∧ ∃ ν, IsSpectralMeasure T v ν ∧ ν ≪ volume) ∧
              (∃ ν, IsSpectralMeasure T (lp.single 2 0 1) ν ∧
                ∀ l r : ℝ, l < r → Ioo l r ⊆ Ioo a b → 0 < ν (Ioo l r)) := by
  sorry

/-- Theorem 1 with a compact support witness and an existential interval.
The conclusion includes a nonzero vector with globally AC spectral measure. -/
theorem weak_disorder : AndersonChallenge.WeakDisorder := by
  sorry

/-- The certificate event is measurable at every finite scale, for either sign of hopping. -/
theorem measurable_event (positive : Bool) (d m : ℕ) (g E η : ℝ)
    (b : S9.CertificateBounds) : MeasurableSet
      {ω : OAI.Anderson.Torus d m → ℝ |
        S9.matrixCertificate (Anderson.Raw.periodic positive g ω) E η b} := by
  sorry

/-- Proposition 5. The same bounds work throughout the energy window. -/
theorem raw_proposition_five {e₂ : ℝ} (he : e₂ ∈ Ioo (0 : ℝ) (1 / 100)) :
    Anderson.RawPropositionFive e₂ := by
  sorry

/-- The last sentence of Proposition 5. The first sufficient scale may depend on E. -/
theorem raw_eventual_half {e₂ : ℝ} (he : e₂ ∈ Ioo (0 : ℝ) (1 / 100)) :
    ∀ d : ℕ, 3 ≤ d → ∀ P : Anderson.Law, P.mean = 0 → P.variance = 1 →
      ∃ c ∈ Ioc (0 : ℝ) (1 / 2), ∀ g : ℝ, 0 < g → g < c →
        ∃ b : S9.CertificateBounds, ∀ E ∈ OAI.Anderson.energyWindow d e₂,
          ∃ m₀ : ℕ, ∀ m ≥ m₀, 1 / 2 ≤ Anderson.Raw.probability true P d g E b m := by
  sorry

/-- Corollary 6. One coupling threshold is chosen before the site law,
the realization and the probability space. -/
theorem uniform_weak_disorder {e₂ : ℝ} (he : e₂ ∈ Ioo (0 : ℝ) (1 / 100)) :
    AndersonChallenge.UniformWeakDisorder e₂ := by
  sorry

end AndersonPalomar
