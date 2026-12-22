module

public import General.ConcreteProgramGeometry

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Ordinary tile representatives on the coarse grid, with two disjoint
anchor choices on the first pass, for a preliminary and a later birth. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open AndersonAC.S78 Split History
open scoped Classical

variable {d m : ℕ} {g Ch : ℝ} (U : Anchors d m g)

def ordinaryAnchor (k : ℕ) (x : Torus d m) : Torus d m :=
  if k = startDepth g then U.pick (home g x) true
  else (block_nonempty (home (gridCoupling k) x)).choose

theorem ordinary_near (hd : 1 ≤ d) (hm : 0 < m) (hk : d ≤ startDepth g)
    {k : ℕ} (h : startDepth g ≤ k) (hc : (d:ℝ) ≤ Ch) (x : Torus d m) :
    physicalDistance d m x (ordinaryAnchor U k x) ≤ Ch * reachBound d (k+1) := by
  rw [ordinaryAnchor]
  split
  · rename_i he
    subst k
    exact U.nearby hd hm hc x true
  · have hh := block_diameter (j := home (gridCoupling k) x) hm (mem_tile.mpr rfl)
        (block_nonempty _).choose_spec
    rw [gridDepth] at hh
    refine hh.trans ((diam_le_sep (hk.trans h)).trans ?_)
    have hh' : separationRadius k ≤ separationRadius (k+1) :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : 8*k ≤ 8*(k+1))
    have hc' : (1:ℝ) ≤ Ch := (show (1:ℝ) ≤ d by exact_mod_cast hd).trans hc
    exact (hh'.trans (sep_le_reach hd _)).trans
      (le_mul_of_one_le_left (by unfold reachBound; positivity) hc')

end Anderson.Scheduling.Schedule.Replay
