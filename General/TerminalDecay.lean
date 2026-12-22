module

public import General.FarRows
public import General.FourierData

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The terminal distance can be used in the decay hypothesis. At the
distances needed for the inverse tilt it dominates half the physical
distance, simultaneously for every accepted prefix. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson AndersonAC.S45
open scoped Classical

variable {d m : ℕ} {g H C : ℝ}

theorem reach_small (hd : 1 ≤ d) (ht : 0 < initial g m) (hs : initial g m ≤ 1) :
    (reach d g m : ℝ) ≤ 2 * power (initial g m) (-2) := by
  have hh : initial g m ^ (-S78.nu d) ≤ power (initial g m) (-2) :=
    Real.rpow_le_rpow_of_exponent_ge ht hs (by linarith [(nu_range hd).2])
  have hl : 1 ≤ power (initial g m) (-2) := by
    change 1 ≤ initial g m ^ (-2 : ℝ)
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge ht hs (by norm_num : (-2:ℝ) ≤ 0)
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg ht.le (-S78.nu d))
  unfold reach
  linarith

variable (T : ∀ a : Block d m g, PreScore a C) (ω : Sample d m) (D : Data (Torus d m))

def TerminalDecay (H : ℝ) : Prop :=
  ∀ n ≤ visitCount d m g, Prior T ω D n →
    let L := kept (actual T ω) n
    ∀ i j : L, ‖((D.live L).state D.r).h D.t i j‖ ≤ H / Real.sqrt D.t *
      Real.exp (-2 * D.t * S78.terminalDistance (S78.nnGraph d m) Lᶜ i.val j.val / H)

theorem far_of_terminal (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1)
    (hn : 2 ≤ startDepth g) (hm : 4 * startDepth g ≤ m) (hH : 8 ≤ H)
    (ht : D.t = initial g m) (h : TerminalDecay T ω D H) :
    FarEntries H T ω D := by
  have hpos := D.ht
  have hH' : 0 < H := by linarith
  have hle : initial g m ≤ 1 := initial_small hg hs (by omega) (by omega)
  have hr := reach_small hd (ht ▸ hpos) hle
  rw [← ht] at hr
  intro n hv hp L i j hsep
  have hh : (98/100:ℝ) * S78.physicalDistance d m i.val j.val - reach d g m ≤
      S78.terminalDistance (S78.nnGraph d m) Lᶜ i.val j.val :=
    (prefix_bounds ω (numerics T ω) hd hg hs hn hm n hv).2.2 _ _
  have hx := mul_le_mul_of_nonneg_right hH (show 0 ≤ power D.t (-2) from
    Real.rpow_nonneg hpos.le _)
  have hy : S78.physicalDistance d m i.val j.val ≤
      2 * S78.terminalDistance (S78.nnGraph d m) Lᶜ i.val j.val := by
    linarith [show 0 ≤ power D.t (-2) from Real.rpow_nonneg hpos.le _]
  refine (h n hv hp i j).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hH'.le)) (by positivity))
  linarith [mul_le_mul_of_nonneg_left hy hpos.le]

end Anderson.Scheduling
