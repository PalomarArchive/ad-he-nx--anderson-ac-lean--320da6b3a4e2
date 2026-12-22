module

public import General.Visit
public import General.ScaleWindow

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Scheduling a whole tile fits the polynomial dimension bound in
the stopped trial estimate. There is no factor for the torus volume. -/
noncomputable section
namespace Anderson.Scheduling
open Scales AndersonAC.S45

variable {d m : ℕ} {g : ℝ}

theorem size_rate (hg : 0 < g) (hs : g ≤ 1) (hn : 1 ≤ startDepth g)
    (hm : startDepth g ≤ m) :
    (width d g : ℝ) ≤ power (level g (startDepth g) m) (-6 * ((2*d : ℕ):ℝ)) := by
  rw [level_start]
  obtain ⟨ht,hl,_⟩ := initial_bracket hg hs hm
  have h4 : (4:ℝ) ≤ 4 ^ startDepth g := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn
  have h : (4:ℝ)^startDepth g ≤ ((initial g m)⁻¹)^2 :=
    by nlinarith [sq_nonneg ((initial g m)⁻¹-2)]
  have he : -6 * ((2*d : ℕ):ℝ) = -((2*(6*d) : ℕ):ℝ) := by push_cast; ring
  unfold width
  change _ ≤ initial g m ^ (-6 * ((2*d : ℕ):ℝ))
  rw [he,Real.rpow_neg ht.le,Real.rpow_natCast,← inv_pow,pow_mul ((initial g m)⁻¹) 2 (6*d)]
  push_cast
  rw [Nat.mul_comm 6 (startDepth g),pow_mul,← pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

theorem size_control {C : ℝ} (hc : 1 ≤ C) (hg : 0 < g) (hs : g ≤ 1)
    (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m) (j : Block d m g) :
    ((tileOrder j).sites.card : ℝ) ≤ C * power (level g (startDepth g) m)
      (-6 * ((2*d : ℕ):ℝ)) := by
  have h := size_rate (d := d) hg hs hn hm
  rw [tileOrder_size j hm]
  exact h.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans h) hc)

end Anderson.Scheduling
