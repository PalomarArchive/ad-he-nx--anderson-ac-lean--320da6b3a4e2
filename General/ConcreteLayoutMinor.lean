module

public import General.ConcreteTraceMinor
public import General.RetryIndex

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Extending a partially revealed diagonal. At a new site the true scalar
is tried first. If it would give a singular principal minor, use the
first admissible scalar from a bounded countable list. Such a choice
always exists because there are only finitely many forbidden values.

Completing all unqueried coordinates temporarily gives an everywhere
invertible input to the deterministic stopped-trial constructor. No
unread coordinate is used in this completion.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Rescue
open MeasureTheory Set Matrix
open scoped Classical

variable {ι : Type} [DecidableEq ι]

structure Partial (ι : Type) where
  seen : Finset ι
  values : ι → ℝ

namespace Partial

def blank (ι : Type) : Partial ι := ⟨∅,0⟩

def unitAt (M : Matrix ι ι ℝ) (v : ι → ℝ) (T : Finset ι) :=
  IsUnit (((M + Matrix.diagonal v).submatrix
    (fun i : T => i.val) (fun i : T => i.val)).det)

def Good (s : Partial ι) (M : Matrix ι ι ℝ) : Prop :=
  ∀ T ⊆ s.seen, unitAt M s.values T

def Bounded (s : Partial ι) (L : ℝ) : Prop := ∀ i, |s.values i| ≤ L

theorem blank_good (M : Matrix ι ι ℝ) : (blank ι).Good M := by
  intro T h
  have he : T = ∅ := Finset.Subset.antisymm h (Finset.empty_subset _)
  subst T
  simp [unitAt]

omit [DecidableEq ι] in
theorem blank_bounded {L : ℝ} (h : 0 ≤ L) : (blank ι).Bounded L := by
  intro i
  simpa [blank] using h

theorem unitAt_congr (M : Matrix ι ι ℝ) (v w : ι → ℝ) (T : Finset ι)
    (h : ∀ i ∈ T, v i = w i) : unitAt M v T ↔ unitAt M w T := by
  have he : (M + Matrix.diagonal v).submatrix (fun i : T => i.val) (fun i : T => i.val) =
      (M + Matrix.diagonal w).submatrix (fun i : T => i.val) (fun i : T => i.val) := by
    ext x y
    simp [Matrix.diagonal_apply,h x.val x.property]
  unfold unitAt
  rw [he]

variable (s : Partial ι) (M : Matrix ι ι ℝ) (L : ℝ) (x : ι) (y : ℝ)

def put : Partial ι := ⟨insert x s.seen,Function.update s.values x y⟩

theorem update_matrix (v : ι → ℝ) :
    M + Matrix.diagonal (Function.update v x y) =
      (M + Matrix.diagonal (Function.update v x 0)) + Matrix.diagonal (Pi.single x y) := by
  ext i j
  by_cases hi : i = x
  · subst i
    by_cases hj : x = j <;> simp [hj]
  · simp [Matrix.diagonal_apply,hi]

theorem bad_unique (hs : s.Good M) {T : Finset ι} (hT : T ⊆ insert x s.seen)
    {u v : ℝ} (hu : ¬unitAt M (Function.update s.values x u) T)
    (hv : ¬unitAt M (Function.update s.values x v) T) : u = v := by
  by_cases hx : x ∈ T
  · have hh : T.erase x ⊆ s.seen := by
      intro i hi
      obtain ⟨hi',hi⟩ := Finset.mem_erase.mp hi
      exact (Finset.mem_insert.mp (hT hi)).resolve_left hi'
    have h' := (unitAt_congr M s.values (Function.update s.values x 0) (T.erase x)
      (fun i hi => (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _).symm)).mp (hs _ hh)
    unfold unitAt at hu hv h'
    rw [update_matrix] at hu hv
    exact minor_unique _ x T hx h' hu hv
  · have hh : T ⊆ s.seen := by
      intro i hi
      exact (Finset.mem_insert.mp (hT hi)).resolve_left (fun h : i = x => hx (h ▸ hi))
    exact (hu ((unitAt_congr M s.values _ T fun i hi =>
      (Function.update_of_ne (fun h : i = x => hx (h ▸ hi)) _ _).symm).mp (hs T hh))).elim

def candidate : ℕ → ℝ
  | 0 => y
  | n+1 => L / (n+1 : ℝ)

theorem candidate_le (hL : 0 < L) (hy : |y| ≤ L) (n : ℕ) :
    |candidate L y n| ≤ L := by
  cases n with
  | zero => exact hy
  | succ n =>
    rw [candidate,abs_of_nonneg (by positivity)]
    exact div_le_self hL.le (by simp)

variable [Fintype ι]

theorem possible (hs : s.Good M) (hL : 0 < L) :
    ∃ n, (s.put x (candidate L y n)).Good M := by
  let bad (T : Finset ι) : Set ℕ := {n | T ⊆ insert x s.seen ∧
    ¬ unitAt M (Function.update s.values x (candidate L y (n+1))) T}
  have hbad (T : Finset ι) : (bad T).Finite := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    have hh := s.bad_unique M x hs ha.1 ha.2 hb.2
    rw [candidate,candidate,div_eq_div_iff (by positivity) (by positivity)] at hh
    exact_mod_cast (add_right_cancel (mul_left_cancel₀ hL.ne' hh)).symm
  obtain ⟨n,hn⟩ := (Set.finite_iUnion hbad).exists_notMem
  refine ⟨n+1,fun T hT => ?_⟩
  by_contra ht
  exact hn (Set.mem_iUnion.mpr ⟨T,hT,ht⟩)

def rejection (n : ℕ) : Set (Partial ι × Matrix ι ι ℝ × ι × ℝ) :=
  {u | ¬ (u.1.put u.2.2.1 (candidate L u.2.2.2 n)).Good u.2.1}

variable [MeasurableSpace ι]

instance : MeasurableSpace (Partial ι) :=
  MeasurableSpace.comap (fun s : Partial ι => (s.seen,s.values)) inferInstance

def choice : ℕ := Retry.selected (rejection L) (s,M,x,y)

def extend : Partial ι :=
  if x ∈ s.seen then s else s.put x (candidate L y (s.choice M L x y))

omit [Fintype ι] in
theorem seen_extend : (s.extend M L x y).seen = insert x s.seen := by
  by_cases hx : x ∈ s.seen <;> simp [extend,put,hx]

omit [Fintype ι] in
theorem unchanged {i : ι} (hi : i ∈ s.seen) : (s.extend M L x y).values i = s.values i := by
  unfold extend
  split
  · rfl
  · rename_i h
    exact Function.update_of_ne (fun he : i = x => h (he ▸ hi)) _ _

omit [Fintype ι] in
theorem extend_eq_put : s.extend M L x y = s.put x ((s.extend M L x y).values x) := by
  by_cases hx : x ∈ s.seen
  · simp [extend,put,hx]
  · simp [extend,put,hx]

omit [Fintype ι] in
theorem corrected (hx : x ∉ s.seen) (h : (s.put x y).Good M) : s.extend M L x y = s.put x y := by
  have he : s.choice M L x y = 0 := Retry.selected_eq (rejection L)
    (ω := (s,M,x,y)) (fun he => he h) (by simp)
  rw [extend,ite_eq_right hx,he,candidate]

theorem extend_good (hs : s.Good M) (hL : 0 < L) : (s.extend M L x y).Good M := by
  rw [extend]
  split
  · exact hs
  obtain ⟨n,hn⟩ := s.possible M L x y hs hL
  have hu := Nat.find_spec (Retry.attempt_exists (rejection L) (s,M,x,y))
  rcases hu with hu|hu
  · exact not_not.mp hu
  · exact (Set.mem_iInter.mp hu n hn).elim

omit [Fintype ι] in
theorem extend_bounded (hs : s.Bounded L) (hL : 0 < L) (hy : |y| ≤ L) :
    (s.extend M L x y).Bounded L := by
  intro i
  unfold extend
  split
  · exact hs i
  · by_cases hi : i = x
    · subst i
      simpa only [put,Function.update_self] using candidate_le L y hL hy (s.choice M L x y)
    · simpa only [put,Function.update_of_ne hi] using hs i

def fill (s : Partial ι) (M : Matrix ι ι ℝ) (L : ℝ) : List ι → Partial ι
  | [] => s
  | x :: xs => (s.extend M L x 0).fill M L xs

def complete := s.fill M L Finset.univ.toList

theorem fill_valid (xs : List ι) (hs : s.Good M) (hL : 0 < L) (hb : s.Bounded L) :
    (s.fill M L xs).Good M ∧ (s.fill M L xs).Bounded L ∧
    (∀ i ∈ s.seen, (s.fill M L xs).values i = s.values i) ∧
    ∀ x ∈ xs, x ∈ (s.fill M L xs).seen := by
  induction xs generalizing s with
  | nil => exact ⟨hs,hb,fun _ _ => rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨hg,hb',hv,hm⟩ := ih _ (s.extend_good M L x 0 hs hL)
      (s.extend_bounded M L x 0 hb hL (by simp [hL.le]))
    refine ⟨hg,hb',fun i hi => (hv _ ?_).trans (s.unchanged M L x 0 hi),?_⟩
    · rw [seen_extend]; exact Finset.mem_insert_of_mem hi
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz'
      · have hle : ∀ (u : Partial ι) (l : List ι), u.seen ⊆ (u.fill M L l).seen := by
          intro u l
          induction l generalizing u with
          | nil => exact Finset.Subset.refl _
          | cons a l ih =>
            rw [fill]
            exact (show u.seen ⊆ (u.extend M L a 0).seen by
              rw [seen_extend]; exact Finset.subset_insert _ _).trans (ih _)
        rw [fill]
        exact hle _ _ (by rw [seen_extend]; exact Finset.mem_insert_self _ _)
      · exact hm _ hz'

theorem complete_valid (hs : s.Good M) (hL : 0 < L) (hb : s.Bounded L) :
    (∀ T, unitAt M (s.complete M L).values T) ∧ (s.complete M L).Bounded L ∧
    ∀ i ∈ s.seen, (s.complete M L).values i = s.values i := by
  obtain ⟨hg,hb',hv,hfull⟩ := s.fill_valid M L Finset.univ.toList hs hL hb
  exact ⟨fun T => hg T (fun x _ => hfull x (by simp)),hb',hv⟩

end Partial
end Anderson.Scheduling.Schedule.Replay.Rescue
