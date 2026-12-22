module

public import General.TagDecay

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Count torus walks hitting a prescribed tile by marking a visit. This
avoids an estimate on the volume of a metric neighbourhood of the tile.
The bound also applies to the simple paths tested by the preliminary pass. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds OAI.Anderson
open scoped ENNReal Classical

abbrev Direction (d : ℕ) := Fin d × Bool

variable {d m R : ℕ}

def displacement (m : ℕ) (u : Direction d) : Torus d m :=
  if u.2 then torusBasisVector u.1 else -(torusBasisVector u.1)

def Follows (x : Fin (R+1) → Torus d m) (u : Fin R → Direction d) : Prop :=
  ∀ j : Fin R, x j.succ = x j.castSucc + displacement m (u j)

def offset (m : ℕ) (u : Fin R → Direction d) (n : ℕ) : Torus d m :=
  ∑ j ∈ Finset.range n, if h : j < R then displacement m (u ⟨j,h⟩) else 0

theorem reconstruct {x : Fin (R+1) → Torus d m} {u : Fin R → Direction d}
    (hx : Follows x u) (j : Fin (R+1)) :
    x j = x 0 + offset m u j.val := by
  rcases j with ⟨n,hn⟩
  induction n with
  | zero => simp [offset]
  | succ n ih =>
    have h : n < R := Nat.lt_of_succ_lt_succ hn
    let j : Fin R := ⟨n,h⟩
    change x j.succ = x 0 + offset m u (n+1)
    have h' : x j.castSucc = x 0 + offset m u n := ih (by omega)
    rw [hx j,h',offset,offset,Finset.sum_range_succ,dif_pos h,add_assoc]

abbrev Code (V : Finset (Torus d m)) (R : ℕ) := V × Fin (R+1) × (Fin R → Direction d)

def walk {V : Finset (Torus d m)} (c : Code V R) (n : Fin (R+1)) : Torus d m :=
  c.1.val + offset m c.2.2 n.val - offset m c.2.2 c.2.1.val

def traceSet (V : Finset (Torus d m)) {R : ℕ} (c : Code V R) : Finset (Torus d m) :=
  Finset.univ.image (walk c) ∩ V

theorem trace_length (V : Finset (Torus d m)) (c : Code V R) :
    (traceSet V c).card ≤ R+1 := by
  exact (Finset.card_le_card Finset.inter_subset_left).trans
    (Finset.card_image_le.trans (by simp))

theorem mark_visit {V : Finset (Torus d m)} {x : Fin (R+1) → Torus d m}
    {u : Fin R → Direction d} (hx : Follows x u) (r : Fin (R+1)) (hr : x r ∈ V) :
    ∃ c : Code V R, walk c = x := by
  refine ⟨(⟨x r,hr⟩,r,u),?_⟩
  funext n
  change x r + offset m u n.val - offset m u r.val = x n
  rw [reconstruct hx r,reconstruct hx n]
  abel

theorem code_count (V : Finset (Torus d m)) (R : ℕ) :
    (Fintype.card (Code V R) : ℝ) = V.card * ((R:ℝ)+1) * (2*(d:ℝ))^R := by
  simp only [Code,Direction,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_fin,Fintype.card_bool]
  push_cast
  ring

def pathFailure (p : ℝ) (V : Finset (Torus d m)) (R : ℕ) :
    Set (Torus d m → Input) :=
  {ω | ∃ (x : Fin (R+1) → Torus d m) (u : Fin R → Direction d),
    Follows x u ∧ Function.Injective x ∧
    ω ∈ many p (Finset.univ.image x ∩ V) (R / divisor d + 1)}

theorem pathFailure_subset (p : ℝ) (V : Finset (Torus d m)) (R : ℕ) :
    pathFailure p V R ⊆ ⋃ c ∈ (Finset.univ : Finset (Code V R)),
      many p (traceSet V c) (R / divisor d + 1) := by
  rintro ω ⟨x,u,hx,_,hw⟩
  obtain ⟨j,hj⟩ : ∃ j, x j ∈ V := by
    obtain ⟨U,hu,hk,_⟩ := hw
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos _) hk)
    obtain ⟨hv',hvV⟩ := Finset.mem_inter.mp (hu hv)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv'
    exact ⟨j,hvV⟩
  obtain ⟨c,hc⟩ := mark_visit hx j hj
  refine mem_iUnion₂.mpr ⟨c,Finset.mem_univ _,?_⟩
  rw [traceSet,hc]
  exact hw

variable {P : Law} (W : Split P (rarity d))

theorem torus_path_test (hd : 1 ≤ d) {S V : Finset (Torus d m)} (hSV : Disjoint S V)
    {A : Set (Torus d m → Input)} (ha : Seen S A) (R : ℕ) :
    (W.ensemble _).real (A ∩ pathFailure (rarity d) V R) ≤
      (W.ensemble _).real A * (V.card * ((R:ℝ)+1)) * (2 * (1/2:ℝ)^R) := by
  refine (measureReal_mono (μ := W.ensemble (Torus d m))
    (inter_subset_inter_right A (pathFailure_subset (rarity d) V R)) (measure_ne_top _ _)).trans ?_
  exact W.path_test hd hSV ha R Finset.univ (traceSet V)
    (fun _ _ => Finset.inter_subset_right) (fun c _ => trace_length V c) _ (by positivity)
    (by rw [Finset.card_univ,code_count])

def tagFailure (V : Finset (Torus d m)) (R : ℕ) :=
  many (rarity d) V (V.card / 8 + 1) ∪ pathFailure (rarity d) V R

theorem first_test (hd : 1 ≤ d) {S V : Finset (Torus d m)} (hSV : Disjoint S V)
    {A : Set (Torus d m → Input)} (ha : Seen S A) (R : ℕ) :
    (W.ensemble _).real (A ∩ tagFailure V R) ≤
      (W.ensemble _).real A * ((1/2:ℝ)^V.card + V.card * ((R:ℝ)+1) * (2 * (1/2:ℝ)^R)) := by
  rw [tagFailure,inter_union_distrib_left]
  refine (measureReal_union_le _ _).trans ?_
  rw [mul_add, ← mul_assoc _ (_ * _) (2 * _)]
  exact add_le_add (W.volume_test hd hSV ha) (W.torus_path_test hd hSV ha R)

end Anderson.Split
