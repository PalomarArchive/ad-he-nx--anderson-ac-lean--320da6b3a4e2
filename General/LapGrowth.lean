module

public import General.LTable
public import General.PolynomialLoss

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scale dependence of the pulled-back energy correction. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open Anderson.LogLoss

theorem lap_growth {C A G u : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hg : 0 ≤ G)
    (hu : 1 ≤ u) :
    Growth u 8 (lapCost C A (G*u)) (lapCost C A G) := by
  have g := Growth.scalar hu hg
  have f {x : ℝ} (h : 0 ≤ x) := Growth.fixed u h
  have m := g.plus (f (by positivity : 0 ≤ 2*(1+C^2))) hu
  have q := g.plus (f (by positivity :
    0 ≤ 2*C*(2*(1+C^2) + C*(C+2*(1+C^2))^2))) hu
  have k := (g.power 2).plus (f (by positivity : 0 ≤ 2*C^2)) hu
  have cs := f (by positivity : 0 ≤ 2*C^2)
  have a1 := (f (by positivity : 0 ≤ 2*C^3)).times m hu
  have a2 := (f (by positivity : 0 ≤ 2*C^2*A)).times m hu
  have a3 := (f (by positivity : 0 ≤ 4*C^4*A)).times q hu
  have am := (((a1.plus a2 hu).times cs hu).plus a3 hu)
  have b1 := ((f (by positivity : 0 ≤ 2*C)).times g hu).power 2
  have b2 := ((cs.times g hu).times (f ha) hu).power 2
  have b3 := ((f (sq_nonneg C)).times k hu).power 2
  have b4 := f (by norm_num : (0:ℝ) ≤ 3)
  have b5 := b1.times (f (by positivity : 0 ≤ A*C^2)) hu
  have b6 := b1.times (f (by positivity : 0 ≤ A*C^2*C^2)) hu
  have b7 := b3.times (f (by positivity : 0 ≤ 4*A^2)) hu
  have b8 := b3.times (f (by positivity : 0 ≤ 4*A^3)) hu
  have c2 := (b4.times ((b5.plus b2 hu).plus b7 hu) hu).times cs hu
  have c1 := (b4.times ((b6.plus (b2.times (f ha) hu) hu).plus b8 hu) hu).times cs hu
  have c3 := (f (by positivity : 0 ≤ C*(2/3))).times c1 hu
  have c4 := (f (by positivity : 0 ≤ C*(1/3))).times c2 hu
  have cw := (c2.plus c3 hu).plus c4 hu
  have cc := (((am.plus c2 hu).plus c1 hu).plus cw hu).plus (f zero_le_one) hu
  exact cc.raise hu (by decide)

end AndersonAC.AgentS45.Logarithmic
