module

public import AndersonAC.S78Metric.Cycle
public import AndersonAC.S78Metric.Count
public import AndersonAC.S78.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A deterministic block estimate for the preliminary deletion pass.
Cycle erasure is inherited from the §7 metric proof. Here the local
hypothesis is the tag test on simple paths, with no group separation. -/
noncomputable section
namespace Anderson.Collapsed
open AndersonAC.SolS78 Set

variable {ι : Type} [DecidableEq ι] {G : SimpleGraph ι} {R : ℕ}

def Sparse (G : SimpleGraph ι) (T : Finset ι) (R : ℕ) : Prop :=
  ∀ xs : List ι, xs.IsChain G.Adj → xs.Nodup → xs.length = R+1 →
    100 * (xs.toFinset ∩ T).card ≤ R

theorem empty_cost (xs : List ι) : pathCost ∅ xs = xs.length - 1 := by
  induction xs with
  | nil => simp [pathCost_nil]
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathCost_singleton]
    | cons y ys =>
      rw [pathCost_cons_cons,ih]
      simp [edgeCost]
      <;> omega

theorem block {T : Finset ι} (h : Sparse G T R) (xs : List ι) (hc : xs.IsChain G.Adj)
    (hn : xs.Nodup) (hl : xs.length = R+1) : 98 * R ≤ 100 * pathCost T xs := by
  have hd := h xs hc hn hl
  have hh := saving_le ∅ T xs
  rw [empty_cost, Finset.empty_union,dcount_eq_inter_card _ _ hn] at hh
  omega

theorem cut (T : Finset ι) (xs : List ι) (h : R < xs.length) :
    pathCost T xs = pathCost T (xs.take (R+1)) + pathCost T (xs.drop R) := by
  calc
    _ = pathCost T (xs.take R ++ xs.drop R) := by rw [List.take_append_drop]
    _ = _ := by
      rw [List.take_succ_eq_append_getElem h, pathCost_append, pathCost_append,
        pathCost_singleton,add_zero]
      have he : bridgeCost T (xs.take R) (xs.drop R) =
          bridgeCost T (xs.take R) [xs[R]] := by
        rw [List.drop_eq_getElem_cons h]
        rfl
      rw [he]

theorem blocks {T : Finset ι} (h : Sparse G T R) (hR : 0 < R)
    (xs : List ι) (hc : xs.IsChain G.Adj) (hn : xs.Nodup) :
    98 * (xs.length-1) ≤ 100 * pathCost T xs + 100 * R := by
  by_cases hx : R < xs.length
  · have hb := block h (xs.take (R+1)) (hc.take _) (hn.sublist (List.take_sublist _ _))
      (by rw [List.length_take,min_eq_left hx])
    have ih := blocks h hR (xs.drop R) (hc.drop _) (hn.sublist (List.drop_sublist _ _))
    rw [List.length_drop] at ih
    rw [cut T xs hx]
    omega
  · omega
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem chain_dist {x y : ι} {xs : List ι} (hc : xs.IsChain G.Adj)
    (hx : xs.head? = some x) (hy : xs.getLast? = some y) :
    G.dist x y ≤ xs.length - 1 := by
  have hn : xs ≠ [] := by rintro rfl; simp at hx
  rw [List.head?_eq_some_head hn] at hx
  rw [List.getLast?_eq_some_getLast hn] at hy
  rw [← Option.some.inj hx, ← Option.some.inj hy]
  exact (G.dist_le (SimpleGraph.Walk.ofSupport xs hn hc)).trans_eq
    (SimpleGraph.Walk.length_ofSupport hn hc)

/-- The coefficient and additive error in the preliminary metric bound. -/
theorem metric {T : Finset ι} (h : Sparse G T R) (hR : 0 < R)
    (hconn : G.Connected) (x y : ι) :
    (98/100:ℝ) * (G.dist x y : ℝ) - R ≤ AndersonAC.S78.terminalDistance G T x y := by
  let B := {n : ℕ | ∃ xs : List ι, xs.IsChain G.Adj ∧ xs.head? = some x ∧
    xs.getLast? = some y ∧ pathCost T xs = n}
  obtain ⟨xs,hc,hx,hy⟩ := exists_chain_of_connected hconn x y
  have hb : B.Nonempty := ⟨_,xs,hc,hx,hy,rfl⟩
  obtain ⟨ys,hyc,hyx,hyy,hycost⟩ := Nat.sInf_mem hb
  obtain ⟨zs,hzc,hzx,hzy,hnd,_,hz⟩ := exists_nodup_subchain T G x y ys hyc hyx hyy
  have hd := chain_dist hzc hzx hzy
  have hblock := blocks h hR zs hzc hnd
  have hineq : 98 * G.dist x y ≤ 100 * sInf B + 100 * R := by omega
  change _ ≤ ((sInf B : ℕ) : ℝ)
  have he : (98:ℝ) * G.dist x y ≤ 100 * (sInf B : ℕ) + 100 * R := by exact_mod_cast hineq
  linarith

end Anderson.Collapsed
