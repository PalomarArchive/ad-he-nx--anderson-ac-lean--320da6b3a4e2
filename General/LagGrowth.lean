module

public import General.LagTable
public import General.PolynomialLoss

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Explicit degrees in the perturbation, pathwise lag and nonlinear
remainder bounds. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open Anderson.LogLoss LagFinal
variable {C A G u : ℝ}

theorem perturb_growth (ha : 0 ≤ A) (hg : 0 ≤ G) (hu : 1 ≤ u) :
    Growth u 2 (perturbCost A (G*u)) (perturbCost A G) := by
  have g := Growth.scalar hu hg
  have a := Growth.fixed u ha
  have b := Growth.fixed u (by norm_num : (0:ℝ) ≤ 2)
  exact ((b.times g hu).times a hu).plus (((g.power 2).plus b hu).times a hu) hu

theorem contract_growth (ha : 0 ≤ A) (hg : 0 ≤ G) (hu : 1 ≤ u) :
    Growth u 4 (contractConst (G*u) A) (contractConst G A) := by
  have g := Growth.scalar hu hg
  have a := Growth.fixed u (sq_nonneg A)
  have b := Growth.fixed u (by norm_num : (0:ℝ) ≤ 2)
  have l := (b.times ((b.times g hu).power 2) hu).times a hu
  have r := (b.times (((g.power 2).plus b hu).power 2) hu).times a hu
  exact l.plus r hu

theorem sum_growth (ha : 0 ≤ A) (hg : 0 ≤ G) (hu : 1 ≤ u) :
    Growth u 4 (sumConst (G*u) A) (sumConst G A) := by
  have g := Growth.scalar hu hg
  have a := Growth.fixed u ha
  have b := Growth.fixed u (by norm_num : (0:ℝ) ≤ 2)
  have l := (b.times ((b.times g hu).power 2) hu).times (a.power 3) hu
  have r := (b.times (((g.power 2).plus b hu).power 2) hu).times (a.power 4) hu
  exact l.plus r hu

theorem forcing_growth (ha : 0 ≤ A) (hg : 0 ≤ G) (hu : 1 ≤ u) :
    Growth u 4 (forcingConst (G*u) A) (forcingConst G A) := by
  have g := Growth.scalar hu hg
  have a := Growth.fixed u ha
  have b := Growth.fixed u (by norm_num : (0:ℝ) ≤ 2)
  have q := Growth.fixed u (by norm_num : (0:ℝ) ≤ 4)
  have l := b.times ((g.plus (a.times b hu) hu).power 2) hu
  have x := (q.times ((b.times g hu).power 2) hu).times (b.times (a.power 2) hu) hu
  have y := (b.times (((g.power 2).plus b hu).power 2) hu).times (a.power 2) hu
  exact l.plus (b.times (x.plus y hu) hu) hu

theorem lag_growth (hc : 0 ≤ C) (ha : 0 ≤ A) (hg : 0 ≤ G) (hu : 1 ≤ u) :
    Growth u 8 (lagCost C A (G*u)) (lagCost C A G) := by
  have g := Growth.scalar hu hg
  have f {x : ℝ} (h : 0 ≤ x) := Growth.fixed u h
  have m := g.plus (f ha) hu
  have z := g.plus (f (by positivity : 0 ≤ 2*A^3)) hu
  have q := g.plus (f (by positivity : 0 ≤ 2*A^2)) hu
  have l := (z.times (f ha) hu).plus (q.times (f (sq_nonneg A)) hu) hu
  have r := ((f (by positivity : 0 ≤ A*C)).times m hu).plus
    (m.times (f (sq_nonneg A)) hu) hu
  have k := l.plus ((f (by norm_num : (0:ℝ) ≤ 2)).times r hu) hu
  have fc := forcing_growth ha hg hu
  have sc := sum_growth ha hg hu
  have b := (f (by positivity : 0 ≤ 2*C^2)).times
    ((f zero_le_one).plus (sc.times fc hu) hu) hu
  have e := (f (by positivity : 0 ≤ 4*C^2)).times fc hu
  exact ((((f hc).times k hu).plus b hu).plus e hu).plus (f zero_le_one) hu

end AndersonAC.AgentS45.Logarithmic
