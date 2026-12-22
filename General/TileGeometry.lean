module

public import General.TilePaths
public import General.Collapsed

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Deterministic consequences of the tag tests, valid at every numerical
prefix of the preliminary pass, including the prospective failing pivot. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set OAI.Anderson AndersonAC.S78
open scoped Classical

variable {d m R : ℕ}

theorem move_of_adj {x y : OAI.Anderson.Torus d m} (h : (nnGraph d m).Adj x y) :
    ∃ u : Direction d, y = x + displacement m u := by
  rw [nnGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨i,hi|hi⟩ | ⟨i,hi|hi⟩
  · exact ⟨(i,true),hi⟩
  · exact ⟨(i,false),by simpa [displacement,sub_eq_add_neg] using hi⟩
  · exact ⟨(i,false),by rw [hi]; simp [displacement]⟩
  · exact ⟨(i,true),by rw [hi]; simp [displacement]⟩

theorem encode_chain (xs : List (OAI.Anderson.Torus d m)) (hc : xs.IsChain (nnGraph d m).Adj)
    (hn : xs.Nodup) (hl : xs.length = R+1) :
    ∃ (x : Fin (R+1) → OAI.Anderson.Torus d m) (u : Fin R → Direction d),
      Follows x u ∧ Function.Injective x ∧ Finset.univ.image x = xs.toFinset := by
  let x (j : Fin (R+1)) := xs[j.val]'(by omega)
  have he (j : Fin R) : ∃ v : Direction d, x j.succ = x j.castSucc + displacement m v :=
    move_of_adj (hc.getElem j.val (by omega))
  choose u hu using he
  refine ⟨x,u,hu,?_,?_⟩
  · intro j k hjk
    exact Fin.ext (hn.getElem_inj_iff.mp hjk)
  · ext a
    rw [Finset.mem_image,List.mem_toFinset,List.mem_iff_get]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact ⟨⟨j.val,by omega⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨⟨j.val,by omega⟩,Finset.mem_univ _,rfl⟩

variable {J : Type} (V : J → Finset (OAI.Anderson.Torus d m)) (I : Finset J)
    (ω : OAI.Anderson.Torus d m → Input) (T : Finset (OAI.Anderson.Torus d m))

def TaggedPrefix : Prop := ∀ x ∈ T, ω x ∈ tagged (rarity d) ∧ ∃ j ∈ I, x ∈ V j

def MeetsFew (R : ℕ) : Prop :=
  ∀ xs : List (OAI.Anderson.Torus d m), xs.IsChain (nnGraph d m).Adj → xs.length = R+1 →
    (I.filter fun j => (xs.toFinset ∩ V j).Nonempty).card ≤ 2^d

theorem prefix_volume (h : TaggedPrefix V I ω T)
    (hdis : (I : Set J).PairwiseDisjoint V)
    (hpass : ∀ j ∈ I, ω ∉ tagFailure (V j) R) :
    8 * T.card ≤ Fintype.card (OAI.Anderson.Torus d m) := by
  let X (j : J) := (V j).filter fun x => ω x ∈ tagged (rarity d)
  have hx (j) (hj : j ∈ I) : 8 * (X j).card ≤ (V j).card := by
    have hh : ω ∉ many (rarity d) (V j) ((V j).card / 8 + 1) :=
      fun ha => hpass j hj (Or.inl ha)
    rw [many_iff] at hh
    unfold X
    omega
  have ht : T ⊆ I.biUnion X := by
    intro x hxt
    obtain ⟨ht,j,hj,hv⟩ := h x hxt
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hv,ht⟩⟩
  refine (Nat.mul_le_mul_left 8 ((Finset.card_le_card ht).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hx).trans ?_
  rw [← Finset.card_biUnion hdis]
  exact Finset.card_le_univ _

theorem prefix_sparse (h : TaggedPrefix V I ω T) (hfew : MeetsFew V I R)
    (hpass : ∀ j ∈ I, ω ∉ tagFailure (V j) R) :
    Collapsed.Sparse (nnGraph d m) T R := by
  intro xs hc hn hl
  obtain ⟨x,u,hx,hin,hset⟩ := encode_chain xs hc hn hl
  let J' := I.filter fun j => (xs.toFinset ∩ V j).Nonempty
  let X (j : J) := (xs.toFinset ∩ V j).filter fun z => ω z ∈ tagged (rarity d)
  have ht : xs.toFinset ∩ T ⊆ J'.biUnion X := by
    intro z hz
    obtain ⟨hz',hzt⟩ := Finset.mem_inter.mp hz
    obtain ⟨hω,j,hj,hv⟩ := h z hzt
    have hzv := Finset.mem_inter.mpr ⟨hz',hv⟩
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,z,hzv⟩,
      Finset.mem_filter.mpr ⟨hzv,hω⟩⟩
  have hj (j) (hjj : j ∈ J') : (X j).card ≤ R / divisor d := by
    by_contra! hbig
    apply hpass j (Finset.mem_filter.mp hjj).1
    right
    refine ⟨x,u,hx,hin,?_⟩
    rw [hset, many_iff]
    exact hbig
  have hh := (Finset.card_le_card ht).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hj))
  rw [Finset.sum_const,smul_eq_mul] at hh
  have hcard : J'.card ≤ 2^d := hfew xs hc hl
  refine (Nat.mul_le_mul_left _
    (hh.trans (Nat.mul_le_mul_right _ hcard))).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_div_le R (divisor d)

theorem prefix_metric (h : TaggedPrefix V I ω T) (hfew : MeetsFew V I R)
    (hpass : ∀ j ∈ I, ω ∉ tagFailure (V j) R)
    (hR : 0 < R) (hconn : (nnGraph d m).Connected) (x y : OAI.Anderson.Torus d m) :
    (98/100:ℝ) * physicalDistance d m x y - R ≤ terminalDistance (nnGraph d m) T x y :=
  Collapsed.metric (prefix_sparse V I ω T h hfew hpass) hR hconn x y

end Anderson.Split
