module

public import General.RowTable
public import General.PolynomialLoss

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! No loss depending on the volume. At scale t the extra cost of these
four estimates is at most the sixteenth power of the logarithm when
the scalar bound grows like its square. -/
noncomputable section
namespace AndersonAC.AgentS45.Logarithmic
open Anderson.LogLoss

variable {C A G u : ℝ}

theorem matrixMean_growth (hc : 0 ≤ C) (ha : 0 ≤ A) (hg : 0 ≤ G) (hu : 1 ≤ u) :
    Growth u 8 (matrixMeanCost C A (G*u) (G*u)) (matrixMeanCost C A G G) := by
  have g := Growth.scalar hu hg
  have f {x : ℝ} (h : 0 ≤ x) := Growth.fixed u h
  have e := g.plus (f (by positivity : 0 ≤ 2*A^2)) hu
  have l := (f (by positivity : 0 ≤ 2*A*C)).times g hu
  have b := ((f (by norm_num : (0:ℝ) ≤ 4)).times g hu).times (f (sq_nonneg A)) hu
  have q := e.times (f (sq_nonneg A)) hu
  have r := ((f (by norm_num : (0:ℝ) ≤ 2)).times e hu).times
    (f (by positivity : 0 ≤ A^3)) hu
  exact (((l.plus b hu).plus q hu).plus r hu).raise hu (by decide)

theorem matrixStack_growth (ha : 0 ≤ A) (hg : 0 ≤ G) (hu : 1 ≤ u) :
    Growth u 8 (matrixStackCost A (G*u)) (matrixStackCost A G) := by
  have g := Growth.scalar hu hg
  have f {x : ℝ} (h : 0 ≤ x) := Growth.fixed u h
  have p := ((g.power 2).plus (f (by norm_num : (0:ℝ) ≤ 2)) hu).power 2
  have q := (f (by norm_num : (0:ℝ) ≤ 4)).times p hu
  have r := ((f (by norm_num : (0:ℝ) ≤ 32)).times (g.power 2) hu).times (f (sq_nonneg A)) hu
  exact ((r.plus (q.times (f (sq_nonneg A)) hu) hu).plus
    (q.times (f (by positivity : 0 ≤ A^4)) hu) hu).raise hu (by decide)

theorem fourth_growth (hc : 0 ≤ C) (ha : 0 ≤ A) (hg : 0 ≤ G) (hu : 1 ≤ u) :
    Growth u 8 (fourthCost C A (G*u) (G*u)) (fourthCost C A G G) := by
  have g := Growth.scalar hu hg
  have f {x : ℝ} (h : 0 ≤ x) := Growth.fixed u h
  have e := (f (by positivity : 0 ≤ C^2 * A^3)).times (g.power 4) hu
  have l := (e.plus (f (by norm_num : (0:ℝ) ≤ 1)) hu).plus (g.times (f ha) hu) hu
  have b := ((f (by norm_num : (0:ℝ) ≤ 8)).times (g.power 2) hu).times (f ha) hu
  have q := (f (by norm_num : (0:ℝ) ≤ 3)).times (g.power 4) hu
  exact ((((f (by norm_num : (0:ℝ) ≤ 4)).times l hu).plus b hu).plus q hu).raise hu (by decide)

theorem rowStack_growth (ha : 0 ≤ A) (hg : 0 ≤ G) (hu : 1 ≤ u) :
    Growth u 8 (rowStackCost A (G*u)) (rowStackCost A G) := by
  have g := Growth.scalar hu hg
  have f {x : ℝ} (h : 0 ≤ x) := Growth.fixed u h
  have l := (f (by norm_num : (0:ℝ) ≤ 16))
  have b := (l.times (g.power 2) hu).times (f ha) hu
  have q := (f (by norm_num : (0:ℝ) ≤ 36)).times (g.power 4) hu
  have r := (l.times (g.power 6) hu).times (f ha) hu
  have z := ((b.plus q hu).plus r hu).plus (g.power 8) hu
  exact (f (by norm_num : (0:ℝ) ≤ 4)).times z hu

end AndersonAC.AgentS45.Logarithmic
