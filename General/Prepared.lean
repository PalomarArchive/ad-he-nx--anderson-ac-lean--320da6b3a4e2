module

public import General.FreeComparison
public import General.FarRows

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The conclusions of the deletion sweep.  The estimates on the actual matrix
are made with the original constant A. A later phase may require a larger
monitor constant C. Enlarging C leaves all readings, decisions and matrices
unchanged. This avoids a circular choice of the constants for the two phases.
-/
noncomputable section
namespace AndersonAC.Monitor
open S45 Matrix
open scoped Matrix.Norms.L2Operator

private theorem larger_prestate {P : Type} [Fintype P] [DecidableEq P]
    {t C B : ℝ} {Λ V : Form P} {s : State P}
    (h : Prestate t C Λ V s) (hc : 0 < C) (hb : C ≤ B) :
    Prestate t B (fun y => max 0 (Λ y)) (fun y => max 0 (V y)) s := by
  have ht := h.scale.1
  have ht' := mul_le_mul_of_nonneg_right hb ht.le
  have hB := hc.trans_le hb
  have h₁ (y : P → ℝ) : 0 ≤ power (l1 y) (4/3) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) _
  have h₂ (y : P → ℝ) : 0 ≤ power (l2sq y) (1/3) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  refine ⟨h.scale,?_,h.symmetric,h.ward,h.K_cap,h.invertible,h.kernel,
    h.row_cap,h.lag_cap,?_,?_,?_,?_⟩
  · intro i
    exact ⟨(h.broad i).1.trans hb,(one_div_le_one_div_of_le hc hb).trans (h.broad i).2.1,
      (h.broad i).2.2.trans hb⟩
  · intro y hy
    refine (h.sharp y hy).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht.le _)) _)
        (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact (mul_le_mul_of_nonneg_left (le_max_right 0 (Λ y)) (mul_pos hc ht).le).trans
        (mul_le_mul_of_nonneg_right ht' (le_max_left _ _))
  · intro y hy
    exact max_le (mul_nonneg (mul_nonneg hB.le (h₁ y)) (h₂ y))
      ((h.fourier y hy).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (h₁ y)) (h₂ y)))
  · intro y hy
    exact max_le (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_pos hB ht).le (h₁ y)) (h₂ y)))
      ((h.dual_fourier y hy).trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ht' (h₁ y)) (h₂ y)) _))
  · exact h.volume.trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht.le _))

/-- The state and reading in a one-step witness survive an increase in the budget.
Taking positive parts permits this even for forms of unspecified sign. -/
theorem Step.enlarge {ι : Type} {D : ℕ} {C B t : ℝ} {kind : MonitorKind}
    {R : Finset ι} {f : ι → ℝ → CMat (Fin D)}
    (h : Step C t kind R f) (hc : 0 < C) (hb : C ≤ B) : Step B t kind R f := by
  cases h with
  | off hz => exact .off hz
  | ofState P H S hS L s Λ V A cols M e r q hz hre hread hpre hrow hD hM hdual =>
    have hB := hc.trans_le hb
    have hlog : 0 ≤ logFactor t := by
      exact add_nonneg zero_le_one (Real.log_nonneg (one_le_div hpre.scale.1 |>.mpr hpre.scale.2.le))
    refine .ofState P H S hS L s _ _ (fun x => max 0 (A x)) cols M e r q hz hre hread
      (larger_prestate hpre hc hb) (hrow.trans (mul_le_mul_of_nonneg_right hb hlog)) ?_ ?_ ?_
    · intro x
      exact (hD x).trans ((mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le).trans
        (mul_le_mul_of_nonneg_right hb (le_max_left _ _)))
    · intro y
      have hy : 0 ≤ l2sq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact max_le (mul_nonneg hB.le hy) ((hM y).trans (mul_le_mul_of_nonneg_right hb hy))
    · intro y hy
      exact (hdual y hy).trans ((mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le).trans
        (mul_le_mul_of_nonneg_right hb (le_max_left _ _)))

end AndersonAC.Monitor

namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson MeasureTheory

variable {P : Law} {d m : ℕ} {g A B C : ℝ} {j : Block d m g} (W : Split P (rarity d))

def PreScore.enlarge (T : PreScore j C) (hb : C ≤ B) : PreScore j B :=
  { T with dimensions := T.dimensions.trans (mul_le_mul_of_nonneg_right hb (by positivity)) }

theorem PreScore.enlarge_admissible (T : PreScore j C) (hc : 0 < C) (hb : C ≤ B)
    (ht : T.Admissible) : (T.enlarge hb).Admissible :=
  fun i k hk ω h => (ht i k hk ω h).enlarge hc hb

/-- Only fields used after the sweep are retained. The bound A is independent
of the monitor budget C. The reference r is deterministic. -/
structure Prepared (A E p a : ℝ) (r : ℂ) (T : ∀ i : Block d m g, PreScore i C) : Prop where
  admissible : ∀ i, (T i).Admissible
  tracks : ∀ ω, Potential.Tracks W g ω.2 (startDepth g) (firstState T ω)
  rare : RareBlocks W T a
  matrix : ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∃ D, PhysicalData (g := g) (A := A) W E r p ω D ∧ Output A T ω D

variable {W} {E p a : ℝ} {r : ℂ} {T : ∀ i : Block d m g, PreScore i C}

theorem Prepared.enlarge (h : Prepared W A E p a r T) (hc : 0 < C) (hb : C ≤ B) :
    Prepared W A E p a r (fun i => (T i).enlarge hb) := by
  refine ⟨fun i => (T i).enlarge_admissible hc hb (h.admissible i),h.tracks,h.rare,?_⟩
  filter_upwards [h.matrix] with ω hw
  obtain ⟨D,hD,ho⟩ := hw
  exact ⟨D,hD,⟨ho.records,ho.active,ho.deleted,ho.distance,ho.estimate,ho.state⟩⟩

end Anderson.Scheduling
