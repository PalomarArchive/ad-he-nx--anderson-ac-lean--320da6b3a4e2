module

public import General.LogLoss

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Estimates with an explicit degree in the common scalar envelope.
The degree only controls dependence on a single varying parameter. -/
noncomputable section
namespace Anderson.LogLoss

structure Growth (u : ℝ) (n : ℕ) (x y : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  bound : x ≤ y * u^n

namespace Growth
variable {u x y a b : ℝ} {n m : ℕ}

theorem fixed (u : ℝ) (hx : 0 ≤ x) : Growth u 0 x x :=
  ⟨hx,hx,by simp⟩

theorem scalar (hu : 1 ≤ u) (hx : 0 ≤ x) : Growth u 1 (x*u) x :=
  ⟨mul_nonneg hx (zero_le_one.trans hu),hx,by simp⟩

theorem raise (h : Growth u n x y) (hu : 1 ≤ u) (hn : n ≤ m) : Growth u m x y :=
  ⟨h.left,h.right,h.bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hu hn) h.right)⟩

theorem plus (h : Growth u n x y) (g : Growth u m a b) (hu : 1 ≤ u) :
    Growth u (max n m) (x+a) (y+b) := by
  refine ⟨add_nonneg h.left g.left,add_nonneg h.right g.right,?_⟩
  rw [add_mul]
  exact add_le_add (h.raise hu (le_max_left _ _)).bound (g.raise hu (le_max_right _ _)).bound

theorem times (h : Growth u n x y) (g : Growth u m a b) (hu : 1 ≤ u) :
    Growth u (n+m) (x*a) (y*b) := by
  have hp := zero_le_one.trans hu
  refine ⟨mul_nonneg h.left g.left,mul_nonneg h.right g.right,?_⟩
  refine (mul_le_mul h.bound g.bound g.left (mul_nonneg h.right (pow_nonneg hp _))).trans_eq ?_
  rw [pow_add]
  ring

theorem power (h : Growth u n x y) (k : ℕ) : Growth u (n*k) (x^k) (y^k) := by
  refine ⟨pow_nonneg h.left _,pow_nonneg h.right _,?_⟩
  exact (pow_le_pow_left₀ h.left h.bound k).trans_eq (by rw [mul_pow,pow_mul])

end Growth
end Anderson.LogLoss
