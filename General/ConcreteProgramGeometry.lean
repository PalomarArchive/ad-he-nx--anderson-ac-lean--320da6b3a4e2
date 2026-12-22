module

public import General.PendingChoice
public import General.Anchors

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A deterministic bound for the cost of clearing every small component at
once, even if all the inspected sites are removed. A cube of side 4^(6j)
can meet at most one snapshot component. In a cube meeting a small one
there are at most 4^j pending sites, and the total size of their inspection
balls is at most 4^(-j) times the volume of the cube. -/

noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open AndersonAC.S78 Split History
open scoped Classical

variable {d m j : ℕ}

def gridCoupling (j : ℕ) : ℝ := ((2:ℝ)^j)⁻¹

theorem gridDepth (j : ℕ) : startDepth (gridCoupling j) = j := by
  have h : ((gridCoupling j)^2)⁻¹ = (4:ℝ)^j := by
    rw [gridCoupling,inv_pow,inv_inv,← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [startDepth,h,Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 4)).ne']
  simp

def reachBound (d j : ℕ) : ℝ := (4:ℝ)^((8 + nu d) * (j:ℝ))

theorem ins_le_sep (j : ℕ) : inspectionRadius j ≤ separationRadius j := by
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : 4*j ≤ 8*j)

theorem sep_le_reach (hd : 1 ≤ d) (j : ℕ) : separationRadius j ≤ reachBound d j := by
  unfold separationRadius reachBound
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (nu_range hd).1.le) (Nat.cast_nonneg _)

/-- We need this only when the initial stage has been taken sufficiently large. -/
theorem diam_le_sep (hdj : d ≤ j) :
    (d:ℝ) * (4:ℝ)^(6*j) ≤ separationRadius j := by
  have hd : d ≤ 4^(2*j) := by
    have hh := Nat.lt_two_pow_self (n := j)
    have hu : (2:ℕ)^j ≤ 4^(2*j) := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have h : (d:ℝ) ≤ (4:ℝ)^(2*j) := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4:ℝ)^(6*j))).trans_eq ?_
  rw [← pow_add,separationRadius,show 2*j+6*j=8*j by omega]

theorem cutoff_bound (hd : 1 ≤ d) (j m : ℕ) : Snapshot.cutoff d j m ≤ 4^j := by
  have h₀ : (0:ℝ) < stageScale 1 j m := by unfold stageScale; positivity
  have h₁ : (stageScale 1 j m)⁻¹ ≤ (4:ℝ)^j := by
    rw [← one_div,div_le_iff₀ h₀,mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 4^j)).mp
      (show 1/(4:ℝ)^j ≤ stageScale 1 j m from le_add_of_nonneg_right (by positivity))
  have h₂ : (stageScale 1 j m)^(-nu d) ≤ (4:ℝ)^j := by
    rw [Real.rpow_neg h₀.le,← Real.inv_rpow h₀.le]
    refine (Real.rpow_le_rpow (by positivity) h₁ (nu_range hd).1.le).trans ?_
    exact Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) (nu_range hd).2
  have h := (Nat.floor_le (by positivity : 0 ≤ (stageScale 1 j m)^(-nu d))).trans h₂
  unfold Snapshot.cutoff
  exact_mod_cast h

variable (A : Finset (Torus d m)) (j : ℕ)

/-- Pending sites selected using the frozen component snapshot. -/
def core : Finset (Torus d m) :=
  if clearingScheduled j m then Snapshot.small A j else ∅

theorem core_small : core A j ⊆ Snapshot.small A j := by
  unfold core
  split
  · exact Finset.Subset.refl _
  · exact Finset.empty_subset _

theorem core_sub : core A j ⊆ A := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp (core_small A j hx)
  exact y.property

theorem close_connected {x y : A}
    (h : physicalDistance d m x.val y.val ≤ separationRadius j) :
    (snapshotGraph d m A (separationRadius j)).Reachable x y := by
  by_cases he : x = y
  · exact he ▸ SimpleGraph.Reachable.refl _
  exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨he,Or.inl h⟩)

theorem small_in_tile (hd : 1 ≤ d) (hdj : d ≤ j) (hm : j ≤ m)
    (b : Block d m (gridCoupling j)) :
    (core A j ∩ startBox m (gridCoupling j) b.val).card ≤ 4^j := by
  let V := core A j ∩ startBox m (gridCoupling j) b.val
  by_cases hn : V.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hx',hxV⟩ := Finset.mem_inter.mp hx
    let a : A := ⟨x,core_sub A j hx'⟩
    have hc := (Snapshot.mem_small A j a).mp (core_small A j hx')
    have he : V ⊆ (Snapshot.members A j a).map (Function.Embedding.subtype _) := by
      intro y hy
      obtain ⟨hy',hyV⟩ := Finset.mem_inter.mp hy
      let z : A := ⟨y,core_sub A j hy'⟩
      refine Finset.mem_map.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      have hh := block_diameter (j := b) (by omega) hxV hyV
      rw [gridDepth] at hh
      exact close_connected A j (hh.trans (diam_le_sep hdj))
    exact (Finset.card_le_card he).trans (by rw [Finset.card_map]; exact hc.trans (cutoff_bound hd _ _))
  · change V.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
    exact Nat.zero_le _

def ball (x : Torus d m) : Finset (Torus d m) :=
  Finset.univ.filter fun y => (nnGraph d m).dist x y ≤ 4^(4*j)

theorem mem_ball {x y : Torus d m} :
    y ∈ ball j x ↔ physicalDistance d m x y ≤ inspectionRadius j := by
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,physicalDistance,inspectionRadius]
  norm_cast

theorem ball_size (hj : 1 ≤ j) (x : Torus d m) : (ball j x).card ≤ (4^(5*j))^d := by
  apply (AndersonAC.SolS78.graphBall_card_le x (4^(4*j))).trans
  apply Nat.pow_le_pow_left
  have h : (4:ℕ)^(4*j+1) ≤ 4^(5*j) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at h
  have := Nat.one_le_pow (4*j) 4 (by decide)
  omega

def zone : Finset (Torus d m) := (core A j).biUnion (ball j)

theorem zone_size (hd : 2 ≤ d) (hdj : d ≤ j) (hm : j ≤ m) :
    4^j * (zone A j).card ≤ Fintype.card (Torus d m) := by
  let q := gridCoupling j
  let I := tileSet d m q
  let V := startBox m q (d := d)
  let Z := fun b : Label d => (core A j ∩ V b).biUnion (ball j)
  have hZ : zone A j ⊆ I.biUnion Z := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨(home q y).val,(home q y).property,
      Finset.mem_biUnion.mpr ⟨y,Finset.mem_inter.mpr ⟨hy,mem_tile.mpr rfl⟩,hxy⟩⟩
  have hsize (b : Label d) (hb : b ∈ I) : 4^j * (Z b).card ≤ (V b).card := by
    let B : Block d m q := ⟨b,hb⟩
    have hv : (V b).card = (4^(6*j))^d := by
      have hL : OAI.Anderson.sideLength m = 4 ^ (6 * startDepth q) * 4 ^ (20*m-6*startDepth q) := by
        rw [show q = gridCoupling j by rfl,gridDepth,OAI.Anderson.sideLength,
          ← pow_add,Nat.add_sub_of_le (by omega : 6*j ≤ 20*m)]
      exact (tile_size_of_mem hL (by positivity) (block_nonempty B)).trans
        (by rw [show q = gridCoupling j by rfl,gridDepth])
    have hz : (Z b).card ≤ 4^j * (4^(5*j))^d := by
      apply Finset.card_biUnion_le.trans
      refine (Finset.sum_le_sum (fun x _ => ball_size j (by omega) x)).trans ?_
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (small_in_tile A j (by omega) hdj hm B)
    rw [hv]
    refine (Nat.mul_le_mul_left _ hz).trans ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  refine (Nat.mul_le_mul_left _ ((Finset.card_le_card hZ).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hsize).trans ?_
  rw [← Finset.card_biUnion (show (I : Set (Label d)).PairwiseDisjoint V from disjoint_tiles _ _ _)]
  exact Finset.card_le_univ _

end Anderson.Scheduling.Schedule.Replay
