module

public import General.TileGeometry

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Regular tiles on the discrete torus, including wrap-around.
A path of R edges fits in a coordinate box of width 2R, so 2R < D
suffices to bound the number of tiles met by the path by 2^d. -/
noncomputable section
namespace Anderson.Split
open OAI.Anderson
open scoped Classical

variable {d m R D N : ℕ}

abbrev Label (d : ℕ) := Fin d → ℕ
def label (D : ℕ) (x : Torus d m) : Label d := fun i => (x i).val / D
def tile (m D : ℕ) (j : Label d) : Finset (Torus d m) :=
  Finset.univ.filter fun x => label D x = j

theorem mem_tile {j : Label d} {x : Torus d m} :
    x ∈ tile m D j ↔ label D x = j := by simp [tile]

theorem disjoint_tiles (m D : ℕ) (I : Finset (Label d)) :
    (I : Set (Label d)).PairwiseDisjoint (tile m D) := by
  intro i _ j _ hij
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    hij ((mem_tile.mp hi).symm.trans (mem_tile.mp hj))

theorem two_choices {L : ℕ} [NeZero L] (hL : L = D * N) (hD : 0 < D)
    (z : ZMod L) (n : ℕ) (hn : n < D) :
    ∃ b : Bool, (z + n).val / D = (z.val / D + (if b then 1 else 0)) % N := by
  have he : z + n = ((z.val + n : ℕ) : ZMod L) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
  have hmm : (z.val+n)%L = (z.val+n)%(D*N) := congrArg (fun l => (z.val+n)%l) hL
  rw [he,ZMod.val_natCast,hmm,Nat.mod_mul_right_div_self]
  have h₁ : z.val / D ≤ (z.val + n) / D := Nat.div_le_div_right (Nat.le_add_right _ _)
  have h₂ : (z.val + n) / D < z.val / D + 2 := by
    rw [Nat.div_lt_iff_lt_mul hD,add_mul]
    have := Nat.lt_div_mul_add (a := z.val) hD
    omega
  by_cases h : (z.val + n) / D = z.val / D
  · exact ⟨false,by simp [h]⟩
  · exact ⟨true,by simp [show (z.val + n) / D = z.val / D + 1 by omega]⟩

theorem adjacent_coordinate {x y : Torus d m} (h : (AndersonAC.S78.nnGraph d m).Adj x y)
    (i : Fin d) : y i = x i ∨ y i = x i + 1 ∨ y i = x i - 1 := by
  obtain ⟨⟨j,b⟩,rfl⟩ := move_of_adj h
  by_cases hij : i = j
  · subst j
    cases b <;> simp [displacement,torusBasisVector,sub_eq_add_neg]
  · left
    cases b <;> simp [displacement,torusBasisVector,hij]

theorem lift_chain (xs : List (Torus d m)) (hc : xs.IsChain (AndersonAC.S78.nnGraph d m).Adj)
    (hl : xs.length = R+1) (i : Fin d) (j : ℕ) (hj : j < xs.length) :
    ∃ n : ℕ, R ≤ n+j ∧ n ≤ R+j ∧
      xs[j] i = (xs[0]'(by omega)) i - R + n := by
  induction j with
  | zero => exact ⟨R,by omega,by omega,by simp⟩
  | succ j ih =>
    obtain ⟨n,h₁,h₂,hn⟩ := ih (by omega)
    rcases adjacent_coordinate (hc.getElem j hj) i with h|h|h
    · exact ⟨n,by omega,by omega,h.trans hn⟩
    · exact ⟨n+1,by omega,by omega,by rw [h,hn,Nat.cast_add,Nat.cast_one,add_assoc]⟩
    · have hpos : 1 ≤ n := by omega
      exact ⟨n-1,by omega,by omega,by rw [h,hn,Nat.cast_sub hpos,Nat.cast_one,add_sub_assoc]⟩

theorem regular_meets_few (I : Finset (Label d)) (hL : sideLength m = D * N) (hR : 2*R < D) :
    MeetsFew (tile m D) I R := by
  intro xs hc hl
  let z (i : Fin d) := (xs[0]'(by omega)) i - R
  let labels (b : Fin d → Bool) : Label d := fun i =>
    ((z i).val / D + (if b i then 1 else 0)) % N
  have hmem {x : Torus d m} (hx : x ∈ xs) :
      label D x ∈ Finset.univ.image labels := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    have hex (i : Fin d) : ∃ b : Bool,
        label D (xs.get j) i = ((z i).val / D + (if b then 1 else 0)) % N := by
      obtain ⟨n,_,hn,hx'⟩ := lift_chain xs hc hl i j.val j.isLt
      change ∃ b : Bool, (xs[j.val] i).val / D = ((z i).val / D + (if b then 1 else 0)) % N
      rw [hx']
      exact two_choices hL (by omega) (z i) n (by omega)
    choose b hb using hex
    exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,funext fun i => (hb i).symm⟩
  have hsub : (I.filter fun j => (xs.toFinset ∩ tile m D j).Nonempty) ⊆
      Finset.univ.image labels := by
    intro j hj
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hx',hxj⟩ := Finset.mem_inter.mp hx
    rw [← mem_tile.mp hxj]
    exact hmem (List.mem_toFinset.mp hx')
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem dyadic_meets_few (I : Finset (Label d)) (n : ℕ) (hn : 6*n ≤ 20*m)
    (hR : 2*R < 4^(6*n)) :
    MeetsFew (tile m (4^(6*n))) I R := by
  refine regular_meets_few (N := 4^(20*m-6*n)) I ?_ hR
  rw [sideLength,← pow_add,Nat.add_sub_of_le hn]

end Anderson.Split
