module

public import General.Panel

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The screened observables define a stopped trial for every list of
previous block decisions. In particular every step has the exact estimator
witness, even away from the typical spectral event. -/
noncomputable section
namespace Anderson.Scheduling.Panel
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45 AndersonAC.Monitor
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} {j : Block d m g}
variable (M : Panel j C) (T : ∀ a : Block d m g, PreScore a C) (E : ℝ) (r : ℂ)

theorem enabled_local (j : Block d m g) {x y : Sample d m} (h : Agrees g (number j+1) x y)
    (i : SiteNum d m) : enabled j x i ↔ enabled j y i := by
  by_cases hh : home g (location d m i) = j
  · have he := (h.2 (location d m i) (by rw [hh]; omega)).1
    simp only [enabled,tagged,mem_preimage,he]
  · simp [enabled,hh]

theorem drive_respects (hm : startDepth g ≤ m) {k : ℕ} (hk : k < width d g)
    {x y : Sample d m} (h : Agrees g (number j+1) x y) :
    M.drive T E r k x = M.drive T E r k y := by
  have he : M.safeAt T E r k x ↔ M.safeAt T E r k y := by
    simp only [safeAt,stateAt,(seen_tag j).2 x y h,inverse_respects T j E r hm hk.le h]
    rw [remaining_respects T j hm hk.le h]
  simp only [drive,he]

theorem read_respects (hm : startDepth g ≤ m) (i : Fin M.s) {k : ℕ} (hk : k < width d g)
    {x y : Sample d m} (h : Agrees g (number j+1) x y) :
    M.read T E r i k x = M.read T E r i k y := by
  funext u z
  simp only [read,stateAt,enabled_local j h u,
    inverse_respects T j E r hm hk.le h]
  rw [remaining_respects T j hm hk.le h]

def score (hm : startDepth g ≤ m) : PreScore j C where
  s := M.s
  kind := M.kind
  dim := M.dim
  run := M.drive T E r
  eval := M.read T E r
  drive := fun k hk => M.drive_known T E r hm (by rwa [tileOrder_size j hm] at hk)
  measurable := M.read_known T E r hm
  hermitian := by
    intro i k ω x z
    unfold read
    split
    · exact (M.view i _).hermitian _ _ _ _ _
    · exact Matrix.isHermitian_zero
  dimensions := M.dimensions
  run_local := by
    intro k hk x y h
    rw [tileOrder_size j hm] at hk
    exact M.drive_respects T E r hm hk h
  eval_local := by
    intro i k hk x y h
    rw [tileOrder_size j hm] at hk
    exact M.read_respects T E r hm i hk h

theorem admissible (hm : startDepth g ≤ m) :
    (M.score T E r hm).Admissible := by
  intro i k hk ω hω
  change Fin M.s at i
  rw [tileOrder_size j hm] at hk
  change k < width d g at hk
  have ha := ((M.drive_iff T E r k ω).mp hω).2 i
  have hh := (M.view i _).step _ _ _ _ _ ha (location d m) (enabled j ω)
    ((tileOrder j).rem k ω.1)
  change Step C (initial g m) (M.kind i) ((tileOrder j).rem k ω.1)
    (M.read T E r i k ω)
  have he : M.read T E r i k ω = fun u => (M.view i (remaining T j k ω)).value
      (initial g m) (stateAt T j E r k _ ω) (location d m u) (enabled j ω u) := by
    funext u z
    rw [read,if_pos hk]
  rw [he]
  exact hh

end Anderson.Scheduling.Panel
