module

public import General.OrderedRec
public import General.PanelScore

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! No circular choice of a matrix trajectory. The provisional state
of tile j is independent of every decision at j or later. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45 AndersonAC.Monitor
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} {j : Block d m g}
variable (T U : ∀ a : Block d m g, PreScore a C)

theorem used_earlier (hm : startDepth g ≤ m) (h : ∀ a, number a < number j → T a = U a)
    {k : ℕ} (hk : k < width d g) (x : Torus d m) :
    used T j k x = used U j k x := by
  ext ω
  rw [used_iff T j hm hk.le,used_iff U j hm hk.le]
  by_cases ha : number (home g x) < number j
  · rw [h _ ha]
  · simp [ha]

theorem remaining_earlier (hm : startDepth g ≤ m) (h : ∀ a, number a < number j → T a = U a)
    {k : ℕ} (hk : k < width d g) (ω : Sample d m) :
    remaining T j k ω = remaining U j k ω := by
  ext i
  exact not_iff_not.mp (Set.ext_iff.mp (used_earlier T U hm h hk i) ω)

theorem inverse_earlier (hm : startDepth g ≤ m) (h : ∀ a, number a < number j → T a = U a)
    {k : ℕ} (hk : k < width d g) (E : ℝ) (r : ℂ) (ω : Sample d m) :
    beforeInverse T j E r k ω = beforeInverse U j E r k ω := by
  simp only [beforeInverse,visible,termValue,used_earlier T U hm h hk]

theorem Panel.same_drive (M : Panel j C) (hm : startDepth g ≤ m)
    (h : ∀ a, number a < number j → T a = U a) (E : ℝ) (r : ℂ) :
    M.drive T E r = M.drive U E r := by
  funext k ω
  have he : M.safeAt T E r k ω ↔ M.safeAt U E r k ω := by
    by_cases hk : k < width d g
    · simp only [safeAt,stateAt,inverse_earlier T U hm h hk E r ω]
      rw [remaining_earlier T U hm h hk ω]
    · simp [safeAt,hk]
  simp only [drive,he]

theorem Panel.same_read (M : Panel j C) (hm : startDepth g ≤ m)
    (h : ∀ a, number a < number j → T a = U a) (E : ℝ) (r : ℂ) :
    M.read T E r = M.read U E r := by
  funext i k ω x z
  by_cases hk : k < width d g
  · simp only [read,stateAt,inverse_earlier T U hm h hk E r ω]
    rw [remaining_earlier T U hm h hk ω]
  · simp [read,hk]

theorem Panel.same_score (M : Panel j C) (hm : startDepth g ≤ m)
    (h : ∀ a, number a < number j → T a = U a) (E : ℝ) (r : ℂ) :
    M.score T E r hm = M.score U E r hm := by
  unfold score
  congr 1
  · exact M.same_drive T U hm h E r
  · exact M.same_read T U hm h E r

end Anderson.Scheduling
