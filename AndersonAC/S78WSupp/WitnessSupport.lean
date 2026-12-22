module

public import AndersonAC.S78Moment.Geometry
-- Modified to use the connectivity theorem.
public import AndersonAC.S78.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
open scoped BigOperators

namespace AndersonAC.SolS78

open AndersonAC.S78

private theorem physicalDistance_comm_support (d m : ℕ) (x y : Torus d m) :
    physicalDistance d m x y = physicalDistance d m y x := by
  simp [physicalDistance, SimpleGraph.dist_comm]

private theorem physicalDistance_triangle_support (d m : ℕ)
    (x y z : Torus d m) :
    physicalDistance d m x z ≤ physicalDistance d m x y + physicalDistance d m y z := by
  change ((nnGraph d m).dist x z : ℝ) ≤
    ((nnGraph d m).dist x y : ℝ) + ((nnGraph d m).dist y z : ℝ)
  exact_mod_cast (nnGraph_connected_proof (d := d) (m := m)).dist_triangle (u := x) (v := y) (w := z)

private theorem witness_support_aux (d m n₀ j : ℕ) (x : Torus d m)
    (L : Finset (BirthLabel (Torus d m))) (h : IsWitness d m n₀ j x L) :
    (∀ a ∈ L, physicalDistance d m x a.anchor ≤ witnessRadius j) ∧
      (∀ a ∈ L, n₀ < a.scale ∧ a.scale ≤ j) := by
  induction h with
  | leaf j x a hj hs hnear =>
      rcases hs with ⟨hscale, hle, _⟩
      constructor
      · intro b hb
        have hb' : b = a := by simpa using hb
        subst b
        have hrad : 0 ≤ witnessRadius j := by
          unfold witnessRadius
          exact le_of_lt (pow_pos (by norm_num : (0 : ℝ) < 4) _)
        linarith
      · intro b hb
        have hb' : b = a := by simpa using hb
        subst b
        exact ⟨hscale, hle⟩
  | @branch j x hj hr hdec centers leaves hnear hsep children ih =>
      have hradChild : witnessRadius (historyEarlier d j) ≤ witnessRadius j / 2 := by
        have hexp : 10 * historyEarlier d j + 1 ≤ 10 * j := by omega
        have hpow :
            (4 : ℝ) ^ (10 * historyEarlier d j) * 4 ≤ (4 : ℝ) ^ (10 * j) := by
          calc
            (4 : ℝ) ^ (10 * historyEarlier d j) * 4 =
                (4 : ℝ) ^ (10 * historyEarlier d j + 1) := by rw [pow_succ]
            _ ≤ (4 : ℝ) ^ (10 * j) :=
              pow_le_pow_right₀ (by norm_num) hexp
        have hpowR : witnessRadius (historyEarlier d j) * 4 ≤ witnessRadius j := by
          simpa [witnessRadius] using hpow
        have hrad : 0 ≤ witnessRadius (historyEarlier d j) := by
          unfold witnessRadius
          exact le_of_lt (pow_pos (by norm_num : (0 : ℝ) < 4) _)
        have htwice : 2 * witnessRadius (historyEarlier d j) ≤ witnessRadius j := by
          calc
            2 * witnessRadius (historyEarlier d j) ≤
                witnessRadius (historyEarlier d j) * 4 := by nlinarith
            _ ≤ witnessRadius j := hpowR
        nlinarith
      constructor
      · intro a ha
        rcases Finset.mem_biUnion.mp ha with ⟨i, _, hia⟩
        have hchild := (ih i).1 a hia
        calc
          physicalDistance d m x a.anchor ≤
              physicalDistance d m x (centers i) +
                physicalDistance d m (centers i) a.anchor :=
            physicalDistance_triangle_support d m x (centers i) a.anchor
          _ ≤ witnessRadius j / 2 + witnessRadius (historyEarlier d j) :=
            add_le_add (hnear i) hchild
          _ ≤ witnessRadius j := by nlinarith [hradChild]
      · intro a ha
        rcases Finset.mem_biUnion.mp ha with ⟨i, _, hia⟩
        have hchild := (ih i).2 a hia
        exact ⟨hchild.1, hchild.2.trans (Nat.le_of_lt hdec)⟩

theorem witness_support_proof (d : ℕ) (hd : 3 ≤ d) :
    ∃ N : ℕ, ∀ m n₀ j x L, N ≤ n₀ → IsWitness d m n₀ j x L →
      (∀ a ∈ L, physicalDistance d m x a.anchor ≤ witnessRadius j) ∧
      (∀ a ∈ L, n₀ < a.scale ∧ a.scale ≤ j) := by
  refine ⟨0, ?_⟩
  intro m n₀ j x L _ h
  exact witness_support_aux d m n₀ j x L h

theorem witness_children_disjoint_proof (d : ℕ) (hd : 3 ≤ d) :
    ∃ N : ℕ, ∀ m n₀ r x y L K, N ≤ n₀ →
      IsWitness d m n₀ r x L → IsWitness d m n₀ r y K →
      3 * witnessRadius r < physicalDistance d m x y → Disjoint L K := by
  refine ⟨0, ?_⟩
  intro m n₀ r x y L K _ hx hy hsep
  classical
  rw [Finset.disjoint_left]
  intro a haL haK
  have hxa := (witness_support_aux d m n₀ r x L hx).1 a haL
  have hya := (witness_support_aux d m n₀ r y K hy).1 a haK
  have hya' : physicalDistance d m a.anchor y ≤ witnessRadius r := by
    rw [physicalDistance_comm_support]
    exact hya
  have hxy : physicalDistance d m x y ≤ 2 * witnessRadius r := by
    calc
      physicalDistance d m x y ≤
          physicalDistance d m x a.anchor + physicalDistance d m a.anchor y :=
        physicalDistance_triangle_support d m x a.anchor y
      _ ≤ witnessRadius r + witnessRadius r := add_le_add hxa hya'
      _ = 2 * witnessRadius r := by ring
  have hrad : 0 ≤ witnessRadius r := by
    unfold witnessRadius
    exact le_of_lt (pow_pos (by norm_num : (0 : ℝ) < 4) _)
  linarith

end AndersonAC.SolS78
