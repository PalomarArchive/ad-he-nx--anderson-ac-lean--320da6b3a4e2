module

public import General.Condition

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Terminating variance-target interpolation from Lemma 2. Every
branching equation is an equality of probability measures. -/
noncomputable section
namespace Anderson.Posterior
open MeasureTheory Set Pruning
open scoped ENNReal

/-- A finite binary tree whose leaves satisfy a specified property.
Its internal nodes are exact convex combinations of their children. -/
inductive Tree (ok : Law → Prop) : Law → Prop
  | leaf {Q : Law} (h : ok Q) : Tree ok Q
  | branch {Q X Y : Law} (p : ℝ) (hp : p ∈ Icc 0 1)
      (hm : Q.μ = combine p X.μ Y.μ) (l : Tree ok X) (r : Tree ok Y) : Tree ok Q

def InCell (P : Law) (root I : Cell) (t : ℝ) (Q : Law) : Prop :=
  Q.variance = t ∧ ∃ (j : ℕ) (J : Cell),
    Desc root j J ∧ J.region ⊆ I.region ∧ Enclosed P J Q

variable {P X Y Q : Law} {root I J : Cell} {t : ℝ} {j : ℕ}

theorem Child.choose (h : Child P I Q) (hd : Desc root j I) :
    ∃ J : Cell, Desc root (j+1) J ∧ J.region ⊆ I.region ∧
      J.width = I.width / 2 ∧ Enclosed P J Q := by
  rcases h with hl | hr
  · exact ⟨I.left, hd.left, I.left_sub, I.width_left, hl.enclosed⟩
  · exact ⟨I.right, hd.right, I.right_sub, I.width_right, hr.enclosed⟩

theorem Child.congr {U : Law} (h : Child P I Q) (he : U.μ = Q.μ) : Child P I U := by
  rcases h with hl | hr
  · exact Or.inl ⟨hl.pos, he.trans hl.eq⟩
  · exact Or.inr ⟨hr.pos, he.trans hr.eq⟩

/-- One step replaces a state by exact-variance endpoints or by pure child
restrictions. The latter strictly decrease the width of the enclosing cell. -/
theorem one_split (h : Enclosed P J Q) (ht : t < Q.variance) :
    ∃ (X Y : Law) (p : ℝ), p ∈ Icc 0 1 ∧ Q.μ = combine p X.μ Y.μ ∧
      ((X.variance = t ∧ Enclosed P J X) ∨ (t < X.variance ∧ Child P J X)) ∧
      ((Y.variance = t ∧ Enclosed P J Y) ∨ (t < Y.variance ∧ Child P J Y)) := by
  obtain ⟨A,B,q,hA,hB,hq,he⟩ := h
  rw [variance_of_combine hq he] at ht
  obtain ⟨l,r,p,hl,hr,hp,hlv,hrv,hm⟩ := split hq ht
  have hl' : l ∈ Icc (0:ℝ) 1 := ⟨hl.1,hl.2.trans hq.2⟩
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hq.1.trans hr.1,hr.2⟩
  let L := mixture A B l hl'
  let R := mixture A B r hr'
  have vl := variance_of_combine (P := L) (X := A) (Y := B) hl' rfl
  have vr := variance_of_combine (P := R) (X := A) (Y := B) hr' rfl
  refine ⟨L,R,p,hp,he.trans (mixture_barycenter A B hl' hr' hp hq hm).symm,?_,?_⟩
  · rcases hlv with hlv | ⟨hz,hv⟩
    · exact Or.inl ⟨vl.trans hlv, A,B,l,hA,hB,hl',rfl⟩
    · refine Or.inr ⟨hv.trans_eq vl.symm, hB.congr ?_⟩
      change (mixture A B l hl').μ = _
      subst l
      exact mixture_zero _ _ _
  · rcases hrv with hrv | ⟨ho,hv⟩
    · exact Or.inl ⟨vr.trans hrv, A,B,r,hA,hB,hr',rfl⟩
    · refine Or.inr ⟨hv.trans_eq vr.symm, hA.congr ?_⟩
      change (mixture A B r hr').μ = _
      subst r
      exact mixture_one _ _ _

theorem tree_of_width (k : ℕ) (hd : Desc root j J) (hs : J.region ⊆ I.region)
    (h : Enclosed P J Q) (ht : t ≤ Q.variance)
    (hw : J.width ^ 2 * (1/4:ℝ)^k ≤ t) : Tree (InCell P root I t) Q := by
  induction k generalizing j J Q with
  | zero =>
    rw [pow_zero,mul_one] at hw
    exact .leaf ⟨le_antisymm ((variance_bound h.inside).trans hw) ht, j,J,hd,hs,h⟩
  | succ k ih =>
    rcases ht.eq_or_lt with he | hlt
    · exact .leaf ⟨he.symm,j,J,hd,hs,h⟩
    obtain ⟨X,Y,p,hp,hm,hX,hY⟩ := one_split h hlt
    have finish (U : Law) (hu : (U.variance = t ∧ Enclosed P J U) ∨
        (t < U.variance ∧ Child P J U)) : Tree (InCell P root I t) U := by
      rcases hu with ⟨he,hU⟩ | ⟨hgt,hchild⟩
      · exact .leaf ⟨he,j,J,hd,hs,hU⟩
      obtain ⟨K,hK,hsK,hwK,hU⟩ := hchild.choose hd
      refine ih hK (hsK.trans hs) hU hgt.le ?_
      rw [hwK]
      rw [pow_succ (1/4:ℝ) k] at hw
      linarith
    exact .branch p hp hm (finish X hX) (finish Y hY)

theorem tree_of_target (hd : Desc root j I) (h : Enclosed P I Q)
    (ht : 0 < t) (hvar : t ≤ Q.variance) : Tree (InCell P root I t) Q := by
  have hh : Filter.Tendsto (fun k : ℕ => I.width ^ 2 * (1/4:ℝ)^k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (1/4:ℝ) < 1)).const_mul (I.width^2)
  obtain ⟨k,hk⟩ := (hh.eventually (gt_mem_nhds ht)).exists
  exact tree_of_width k hd Subset.rfl h hvar (le_of_lt hk)

theorem variance_quarter (hd : Desc root j I) (h : Enclosed P I Q) :
    Tree (InCell P root I (Q.variance/4)) Q :=
  tree_of_target hd h (div_pos Q.variance_pos (by norm_num)) (by linarith [Q.variance_pos])

end Anderson.Posterior
