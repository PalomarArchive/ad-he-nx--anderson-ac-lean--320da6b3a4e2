module

public import General.TileCover

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Exact size of each nonempty tile and the terminal geometry for
every accepted prefix, uniformly in the torus size. -/
noncomputable section
namespace Anderson.Split
open OAI.Anderson
open scoped Classical

variable {d m R D N : ℕ}

theorem tile_size (j : Label d) (hL : sideLength m = D * N) (hD : 0 < D)
    (hj : ∀ i, j i < N) : (tile m D j).card = D^d := by
  let f (x : Torus d m) (i : Fin d) : Fin D := ⟨(x i).val % D,Nat.mod_lt _ hD⟩
  let g (v : Fin d → Fin D) (i : Fin d) : ZMod (sideLength m) := ↑(D * j i + (v i).val)
  have hg (v : Fin d → Fin D) (i : Fin d) : (g v i).val = D * j i + (v i).val := by
    refine ZMod.val_natCast_of_lt ?_
    rw [hL]
    have h := Nat.mul_le_mul_left D (show j i + 1 ≤ N from hj i)
    rw [mul_add,mul_one] at h
    omega
  have hm (v : Fin d → Fin D) : g v ∈ tile m D j := by
    rw [mem_tile]
    funext i
    rw [label,hg, Nat.mul_add_div hD, Nat.div_eq_of_lt (v i).isLt,add_zero]
  have hfg (v : Fin d → Fin D) : f (g v) = v := by
    funext i
    apply Fin.ext
    change (g v i).val % D = _
    rw [hg, Nat.mul_add_mod, Nat.mod_eq_of_lt (v i).isLt]
  have hgf (x : Torus d m) (hx : x ∈ tile m D j) : g (f x) = x := by
    have he := mem_tile.mp hx
    funext i
    have h : (x i).val / D = j i := congrFun he i
    change ((D * j i + (x i).val % D : ℕ) : ZMod (sideLength m)) = _
    rw [← h, Nat.div_add_mod,ZMod.natCast_zmod_val]
  calc
    _ = (Finset.univ : Finset (Fin d → Fin D)).card := by
      exact Finset.card_bij' (fun x _ => f x) (fun v _ => g v)
        (fun _ _ => Finset.mem_univ _) (fun v _ => hm v) hgf (fun v _ => hfg v)
    _ = _ := by simp

theorem tile_size_of_mem {j : Label d} (hL : sideLength m = D * N) (hD : 0 < D)
    (hj : (tile m D j).Nonempty) : (tile m D j).card = D^d := by
  obtain ⟨x,hx⟩ := hj
  rw [← mem_tile.mp hx]
  apply tile_size _ hL hD
  intro i
  have h : (x i).val < D * N := (x i).val_lt.trans_eq hL
  rw [label,Nat.div_lt_iff_lt_mul hD,mul_comm]
  exact h

theorem prefix_geometry (I : Finset (Label d)) (ω : Torus d m → Input)
    (T : Finset (Torus d m)) (h : TaggedPrefix (tile m D) I ω T)
    (hL : sideLength m = D * N) (hR : 0 < R) (hD : 2*R < D)
    (hpass : ∀ j ∈ I, ω ∉ tagFailure (tile m D j) R)
    (hconn : (AndersonAC.S78.nnGraph d m).Connected) :
    8 * T.card ≤ Fintype.card (Torus d m) ∧
    ∀ x y, (98/100:ℝ) * AndersonAC.S78.physicalDistance d m x y - R ≤
      AndersonAC.S78.terminalDistance (AndersonAC.S78.nnGraph d m) T x y :=
  ⟨prefix_volume _ _ _ _ h (disjoint_tiles _ _ _) hpass,
    prefix_metric _ _ _ _ h (regular_meets_few I hL hD) hpass hR hconn⟩

end Anderson.Split
