module

public import General.BlockPast

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial tile diameter. The upper bound on the torus metric and
the coordinate calculation adapt Yao Xu, AgentS78/Construction/
TorusMetric and TileCoverMulti under Apache 2.0. -/
noncomputable section
namespace Anderson.Scheduling
open AndersonAC.S78 Split
open scoped BigOperators

def circDist (m : ℕ) (a : ZMod (OAI.Anderson.sideLength m)) : ℕ :=
  min a.val (OAI.Anderson.sideLength m - a.val)

/-- Circular `ℓ¹` distance on the torus. -/
def l1Dist {d m : ℕ} (x y : Torus d m) : ℕ := ∑ k, circDist m (y k - x k)

private lemma torus_step_adj {d m : ℕ} (hm : 0 < m) (x : Torus d m) (i : Fin d) :
    (nnGraph d m).Adj x (x + OAI.Anderson.torusBasisVector i) := by
  have hlen : 2 ≤ OAI.Anderson.sideLength m := by
    rw [OAI.Anderson.sideLength]
    have hexp : 0 < 20 * m := by omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hexp.ne'
    rw [hn, pow_succ]
    have hpow : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
    omega
  letI : Fact (1 < OAI.Anderson.sideLength m) := ⟨by omega⟩
  rw [nnGraph, SimpleGraph.fromRel_adj]
  constructor
  · intro hxy
    have hcoord := congrArg (fun z : Torus d m => z i) hxy
    have hsum : x i + 1 = x i + 0 := by
      simpa [OAI.Anderson.torusBasisVector] using hcoord.symm
    have h10 : (1 : ZMod (OAI.Anderson.sideLength m)) = 0 := add_left_cancel hsum
    exact one_ne_zero h10
  · exact Or.inl ⟨i, Or.inl rfl⟩

private lemma torus_plus_walk {d m : ℕ} (hm : 0 < m) (i : Fin d) :
    ∀ (x : Torus d m) (n : ℕ),
      ∃ p : (nnGraph d m).Walk x (x + n • OAI.Anderson.torusBasisVector i), p.length = n := by
  intro x n
  induction n generalizing x with
  | zero =>
      have hx : x = x + 0 • OAI.Anderson.torusBasisVector i := by simp
      let p := (SimpleGraph.Walk.nil : (nnGraph d m).Walk x x).copy rfl hx
      exact ⟨p, by simp [p, SimpleGraph.Walk.length_copy]⟩
  | succ n ih =>
      obtain ⟨p, hp⟩ := ih (x + OAI.Anderson.torusBasisVector i)
      have hend : x + OAI.Anderson.torusBasisVector i +
          n • OAI.Anderson.torusBasisVector i =
          x + (n + 1) • OAI.Anderson.torusBasisVector i := by
        simp only [succ_nsmul]
        abel
      let p' := (SimpleGraph.Walk.cons (torus_step_adj hm x i) p).copy rfl hend
      exact ⟨p', by simp [p', SimpleGraph.Walk.length_copy, hp]⟩

private lemma torus_step_sub_adj {d m : ℕ} (hm : 0 < m) (x : Torus d m) (i : Fin d) :
    (nnGraph d m).Adj x (x - OAI.Anderson.torusBasisVector i) := by
  have h := torus_step_adj hm (x - OAI.Anderson.torusBasisVector i) i
  have h' : (nnGraph d m).Adj (x - OAI.Anderson.torusBasisVector i) x := by
    simpa [sub_add_cancel] using h
  exact h'.symm

private lemma torus_minus_walk {d m : ℕ} (hm : 0 < m) (i : Fin d) :
    ∀ (x : Torus d m) (n : ℕ),
      ∃ p : (nnGraph d m).Walk x (x - n • OAI.Anderson.torusBasisVector i), p.length = n := by
  intro x n
  induction n generalizing x with
  | zero =>
      have hx : x = x - 0 • OAI.Anderson.torusBasisVector i := by simp
      let p := (SimpleGraph.Walk.nil : (nnGraph d m).Walk x x).copy rfl hx
      exact ⟨p, by simp [p, SimpleGraph.Walk.length_copy]⟩
  | succ n ih =>
      obtain ⟨p, hp⟩ := ih (x - OAI.Anderson.torusBasisVector i)
      have hend : x - OAI.Anderson.torusBasisVector i -
          n • OAI.Anderson.torusBasisVector i =
          x - (n + 1) • OAI.Anderson.torusBasisVector i := by
        simp only [succ_nsmul]
        abel
      let p' := (SimpleGraph.Walk.cons (torus_step_sub_adj hm x i) p).copy rfl hend
      exact ⟨p', by simp [p', SimpleGraph.Walk.length_copy, hp]⟩

private lemma torus_coord_walk {d m : ℕ} (hm : 0 < m) (x y : Torus d m) (i : Fin d) :
    ∃ p : (nnGraph d m).Walk x (Function.update x i (y i)),
      p.length = (y i - x i).valMinAbs.natAbs := by
  let z : ZMod (OAI.Anderson.sideLength m) := y i - x i
  by_cases hnonneg : 0 ≤ z.valMinAbs
  · let n := z.valMinAbs.toNat
    have hnZ : (n : ℤ) = z.valMinAbs := Int.toNat_of_nonneg hnonneg
    have hcast : (n : ZMod (OAI.Anderson.sideLength m)) = z := by
      calc
        (n : ZMod (OAI.Anderson.sideLength m)) = ((n : ℤ) : ZMod (OAI.Anderson.sideLength m)) := by norm_cast
        _ = (z.valMinAbs : ZMod (OAI.Anderson.sideLength m)) := by rw [hnZ]
        _ = z := ZMod.coe_valMinAbs z
    have hcoord : x i + (n : ZMod (OAI.Anderson.sideLength m)) = y i := by
      dsimp [z] at hcast
      rw [hcast]
      abel
    have hend : x + n • OAI.Anderson.torusBasisVector i = Function.update x i (y i) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [OAI.Anderson.torusBasisVector, hcoord]
      · simp [OAI.Anderson.torusBasisVector, hk]
    obtain ⟨p, hp⟩ := torus_plus_walk hm i x n
    let p' := p.copy rfl hend
    have hp' : p'.length = n := by simpa [p'] using hp
    have hnabs : n = z.valMinAbs.natAbs := by
      exact_mod_cast hnZ.trans (Int.natAbs_of_nonneg hnonneg).symm
    exact ⟨p', by rw [hp', hnabs]⟩
  · have hneg : z.valMinAbs < 0 := lt_of_not_ge hnonneg
    let n := (-z.valMinAbs).toNat
    have hnZ : (n : ℤ) = -z.valMinAbs := Int.toNat_of_nonneg (by omega)
    have hcast : (n : ZMod (OAI.Anderson.sideLength m)) = -z := by
      calc
        (n : ZMod (OAI.Anderson.sideLength m)) = ((n : ℤ) : ZMod (OAI.Anderson.sideLength m)) := by norm_cast
        _ = (-z.valMinAbs : ℤ) := by rw [hnZ]
        _ = -(z.valMinAbs : ZMod (OAI.Anderson.sideLength m)) := by norm_cast
        _ = -z := by rw [ZMod.coe_valMinAbs]
    have hcoord : x i - (n : ZMod (OAI.Anderson.sideLength m)) = y i := by
      dsimp [z] at hcast
      rw [hcast]
      abel
    have hend : x - n • OAI.Anderson.torusBasisVector i = Function.update x i (y i) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [OAI.Anderson.torusBasisVector, hcoord]
      · simp [OAI.Anderson.torusBasisVector, hk]
    obtain ⟨p, hp⟩ := torus_minus_walk hm i x n
    let p' := p.copy rfl hend
    have hp' : p'.length = n := by simpa [p'] using hp
    have hnabs : n = z.valMinAbs.natAbs := by
      have hnonpos : z.valMinAbs ≤ 0 := le_of_lt hneg
      exact_mod_cast hnZ.trans (Int.ofNat_natAbs_of_nonpos hnonpos).symm
    exact ⟨p', by rw [hp', hnabs]⟩

private lemma torus_coord_dist_le {d m : ℕ} (hm : 0 < m) (x y : Torus d m) (i : Fin d) :
    (nnGraph d m).dist x (Function.update x i (y i)) ≤
      (y i - x i).valMinAbs.natAbs := by
  obtain ⟨p, hp⟩ := torus_coord_walk hm x y i
  calc
    (nnGraph d m).dist x (Function.update x i (y i)) ≤ p.length := SimpleGraph.dist_le p
    _ = (y i - x i).valMinAbs.natAbs := hp

private def updateOn {d m : ℕ} (x y : Torus d m) (s : Finset (Fin d)) : Torus d m :=
  fun i => if i ∈ s then y i else x i

private lemma torus_update_walk {d m : ℕ} (hm : 0 < m) :
    ∀ (s : Finset (Fin d)) (x y : Torus d m),
      ∃ p : (nnGraph d m).Walk x (updateOn x y s), True := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
      intro x y
      have hxy : x = updateOn x y ∅ := by
        funext i
        simp [updateOn]
      exact ⟨(SimpleGraph.Walk.nil : (nnGraph d m).Walk x x).copy rfl hxy, trivial⟩
  | @insert i s hi ih =>
      intro x y
      let x' : Torus d m := Function.update x i (y i)
      obtain ⟨p₁, _⟩ := torus_coord_walk hm x y i
      obtain ⟨p₂, _⟩ := ih x' y
      have htarget : updateOn x' y s = updateOn x y (insert i s) := by
        funext k
        by_cases hki : k = i
        · subst k
          simp [updateOn, x', hi]
        · simp [updateOn, x', hki]
      let p₂' := p₂.copy rfl htarget
      exact ⟨p₁.append p₂', trivial⟩

private lemma nnGraph_connected_of_pos {d m : ℕ} (hm : 0 < m) :
    (nnGraph d m).Connected := by
  refine { preconnected := ?_, nonempty := ⟨(0 : Torus d m)⟩ }
  intro x y
  obtain ⟨p, _⟩ := torus_update_walk hm Finset.univ x y
  have hxy : updateOn x y Finset.univ = y := by
    funext i
    simp [updateOn]
  exact (p.copy rfl hxy).reachable

private lemma torus_dist_le_coordinate_sum {d m : ℕ} (hm : 0 < m) (x y : Torus d m) :
    (nnGraph d m).dist x y ≤ ∑ i : Fin d, (y i - x i).valMinAbs.natAbs := by
  classical
  let w : Fin d → ℕ := fun i => (y i - x i).valMinAbs.natAbs
  have hconn := nnGraph_connected_of_pos (d := d) hm
  have haux : ∀ s : Finset (Fin d),
      (nnGraph d m).dist x (updateOn x y s) ≤ ∑ i ∈ s, w i := by
    intro s
    induction s using Finset.induction with
    | empty =>
        have hxx : updateOn x y ∅ = x := by
          funext i
          simp [updateOn]
        simp [hxx]
    | @insert i s hi ih =>
        let x' : Torus d m := updateOn x y s
        have hxi : x' i = x i := by simp [x', updateOn, hi]
        have htarget : Function.update x' i (y i) = updateOn x y (insert i s) := by
          funext k
          by_cases hki : k = i
          · subst k
            simp [x', updateOn, hi]
          · simp [x', updateOn, hki]
        have hcoord0 := torus_coord_dist_le hm x' y i
        have hcoord : (nnGraph d m).dist x' (updateOn x y (insert i s)) ≤ w i := by
          simpa [htarget, hxi, w] using hcoord0
        calc
          (nnGraph d m).dist x (updateOn x y (insert i s)) ≤
              (nnGraph d m).dist x x' + (nnGraph d m).dist x' (updateOn x y (insert i s)) :=
            hconn.dist_triangle
          _ ≤ (∑ k ∈ s, w k) + w i := add_le_add ih hcoord
          _ = ∑ k ∈ insert i s, w k := by rw [Finset.sum_insert hi]; simp [add_comm]
  have hxy : updateOn x y Finset.univ = y := by
    funext i
    simp [updateOn]
  calc
    (nnGraph d m).dist x y = (nnGraph d m).dist x (updateOn x y Finset.univ) := by rw [hxy]
    _ ≤ ∑ i ∈ Finset.univ, w i := haux Finset.univ
    _ = ∑ i : Fin d, (y i - x i).valMinAbs.natAbs := by simp [w]

private lemma circDist_eq_natAbs {m : ℕ} (a : ZMod (OAI.Anderson.sideLength m)) :
    circDist m a = a.valMinAbs.natAbs := by
  unfold circDist
  exact (ZMod.valMinAbs_natAbs_eq_min a).symm

variable {d m : ℕ} {g : ℝ}

theorem circDist_cast_sub (a b : ℕ) (ha : a < OAI.Anderson.sideLength m) (hb : b < OAI.Anderson.sideLength m) :
    circDist m ((a : ZMod (OAI.Anderson.sideLength m)) - (b : ZMod (OAI.Anderson.sideLength m))) =
      min (if b ≤ a then a - b else b - a) (OAI.Anderson.sideLength m - (if b ≤ a then a - b else b - a)) := by
  unfold circDist
  by_cases hab : b ≤ a
  · rw [if_pos hab]
    have : (a : ZMod (OAI.Anderson.sideLength m)) - (b : ZMod (OAI.Anderson.sideLength m)) = ((a - b : ℕ) : ZMod (OAI.Anderson.sideLength m)) := by
      rw [Nat.cast_sub hab]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg hab]
    have : (a : ZMod (OAI.Anderson.sideLength m)) - (b : ZMod (OAI.Anderson.sideLength m)) =
        ((OAI.Anderson.sideLength m - (b - a) : ℕ) : ZMod (OAI.Anderson.sideLength m)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]
      ring
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [min_comm]
    congr 1
    omega

theorem block_diameter {j : Block d m g} {x y : Torus d m}
    (hm : 0 < m) (hx : x ∈ startBox m g j.val) (hy : y ∈ startBox m g j.val) :
    physicalDistance d m x y ≤ (d:ℝ) * (4:ℝ)^(6*startDepth g) := by
  let L : ℕ := 4^(6*startDepth g)
  have hL : 0 < L := by unfold L; positivity
  have hx' (k : Fin d) : (x k).val / L = j.val k := congrFun (mem_tile.mp hx) k
  have hy' (k : Fin d) : (y k).val / L = j.val k := congrFun (mem_tile.mp hy) k
  have hk : ∀ k, circDist m (y k - x k) ≤ L := by
    intro k
    have e1 : y k = (((y k).val : ℕ) : ZMod (OAI.Anderson.sideLength m)) :=
      (ZMod.natCast_zmod_val _).symm
    have e2 : x k = (((x k).val : ℕ) : ZMod (OAI.Anderson.sideLength m)) :=
      (ZMod.natCast_zmod_val _).symm
    rw [e1, e2, circDist_cast_sub _ _ (ZMod.val_lt _) (ZMod.val_lt _)]
    have h1 := Nat.div_add_mod (x k).val L
    have h2 := Nat.div_add_mod (y k).val L
    have h3 := Nat.mod_lt (x k).val hL
    have h4 := Nat.mod_lt (y k).val hL
    rw [hx' k] at h1
    rw [hy' k] at h2
    generalize L * j.val k = G at h1 h2
    simp only [min_def]
    split_ifs <;> omega
  have hsum : l1Dist x y ≤ d * L := by
    unfold l1Dist
    calc ∑ k, circDist m (y k - x k) ≤ ∑ _k : Fin d, L := Finset.sum_le_sum fun k _ => hk k
      _ = d * L := by simp
  have h := torus_dist_le_coordinate_sum hm x y
  have hd : (nnGraph d m).dist x y ≤ l1Dist x y := by simpa [l1Dist,circDist_eq_natAbs] using h
  have hl := hd.trans hsum
  unfold physicalDistance
  unfold L at hl
  exact_mod_cast hl

end Anderson.Scheduling
