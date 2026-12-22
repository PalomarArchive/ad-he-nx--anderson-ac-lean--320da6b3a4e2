module

public import General.ConcreteDecaySchur
public import General.ConcreteDecayTrial
public import General.ConcreteTracePhysical
public import AndersonAC.S78.EndpointAlgebra

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Exterior sources for a committed Schur change. The new column
is zero on removed indices. Subtraction cancels the unit source at
a surviving column, leaving support only near the removed set. -/
noncomputable section
namespace Anderson.Sweep.Change
open AndersonAC S78 S6 AgentS78Geo Scheduling
variable {d m : ℕ} {E t c : ℝ} {r : Torus d m → ℂ}
  {p : Potential (Torus d m)} {s s' : Endpoint (Torus d m)}

def realBlock (s : Endpoint (Torus d m)) : Matrix (Torus d m) (Torus d m) ℝ :=
  fun i j => if i ∈ s.active ∧ j ∈ s.active then (s.M i j).re else 0

def col (s : Endpoint (Torus d m)) (j : Torus d m) : EuclideanSpace ℂ (Torus d m) :=
  WithLp.toLp 2 fun i => s.g i j

theorem real_symm (h : IsDampedEndpoint s r t) : (realBlock s).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [realBlock,and_comm (a := j ∈ s.active) (b := i ∈ s.active),(h.1 j i).1]

theorem real_entry (h : IsDampedEndpoint s r t) (i j : Torus d m)
    (hi : i ∈ s.active) (hj : j ∈ s.active) :
    (realBlock s i j : ℂ) = s.M i j := by
  simp only [realBlock,ite_eq_left (And.intro hi hj)]
  exact Complex.ext rfl (by rw [Complex.ofReal_im,(h.1 i j).2])

theorem equation (h : IsDampedEndpoint s r t) (j : Torus d m) (hj : j ∈ s.active) :
    Matrix.toEuclideanLin (dampedMatrix (realBlock s) t r) (col s j) =
      EuclideanSpace.single j 1 := by
  ext i
  rw [toEuclideanLin_apply',PiLp.single_apply]
  by_cases hi : i ∈ s.active
  · have hs := congrArg (fun A : Matrix s.active s.active ℂ => A ⟨i,hi⟩ ⟨j,hj⟩) h.2.2.1
    simp only [Matrix.mul_apply,Matrix.one_apply,Subtype.mk.injEq] at hs
    rw [← hs]
    let f := fun k => dampedMatrix (realBlock s) t r i k * s.g k j
    have hu : ∑ k, f k = ∑ k ∈ s.active, f k := by
      exact (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by
        simp [f,h.2.1 k j (Or.inl hk)])).symm
    change ∑ k, f k = _
    rw [hu,Finset.sum_subtype s.active (fun k => Iff.rfl) f]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with ⟨k,hk⟩
    simp only [f,dampedMatrix,Matrix.sub_apply,Matrix.map_apply,Matrix.submatrix_apply,
      Matrix.smul_apply,Matrix.diagonal_apply,Subtype.mk.injEq,real_entry h i k hi hk]
  · have hij : i ≠ j := by rintro rfl; contradiction
    rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i = k
    · subst k
      simp [col,h.2.1 i j (Or.inl hi)]
    · simp [dampedMatrix,realBlock,hi,Matrix.diagonal_apply_ne _ hk]

theorem col_norm (h : IsDampedEndpoint s r t) (j : Torus d m) (hj : j ∈ s.active)
    (ht : 0 < t) (hc : 0 < c) (hr : ∀ i, c ≤ (r i).im) :
    ‖col s j‖ ≤ 1 / (t*c) := by
  have hh := damped_lower _ (real_symm h) t c ht.le r hr (col s j)
  rw [equation h j hj,PiLp.norm_single,norm_one] at hh
  exact (le_div_iff₀' (by positivity)).mpr hh

def dist (s : Endpoint (Torus d m)) :=
  terminalDistance (nnGraph d m) (Finset.univ \ s.active)

def radius (s s' : Endpoint (Torus d m)) (i : Torus d m) :=
  max (distanceToCore (dist s) (s.active \ s'.active) i - 1) 0

def FarRows (s s' : Endpoint (Torus d m)) :=
  ∀ i ∈ s.active, (∀ o ∈ s.active \ s'.active, 1 < dist s i o) →
    ∀ j ∈ s'.active, s.M i j = s'.M i j

theorem source (h : IsDampedEndpoint s r t) (h' : IsDampedEndpoint s' r t)
    (hsub : s'.active ⊆ s.active) (heq : FarRows s s')
    (j : Torus d m) (hj : j ∈ s'.active) (i : Torus d m) (hi : 0 < radius s s' i) :
    (Matrix.toEuclideanLin (dampedMatrix (realBlock s) t r) (col s' j - col s j)) i = 0 := by
  have hfar := far_of_radius_pos _ _ _ hi
  have hmul : (Matrix.toEuclideanLin (dampedMatrix (realBlock s) t r) (col s' j)) i =
      (Matrix.toEuclideanLin (dampedMatrix (realBlock s') t r) (col s' j)) i := by
    rw [toEuclideanLin_apply',toEuclideanLin_apply']
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ s'.active
    · by_cases hic : i ∈ s.active
      · have hi' : i ∈ s'.active := by
          by_contra hn
          exact (lt_irrefl (1:ℝ)) ((hfar i (Finset.mem_sdiff.mpr ⟨hic,hn⟩)).trans_le
            ((terminalDistance_self _ _ i).trans_le (by norm_num)))
        simp only [dampedMatrix,Matrix.sub_apply,Matrix.map_apply,real_entry h _ _ hic (hsub hk),
          real_entry h' _ _ hi' hk,heq i hic hfar k hk]
      · have hn : i ∉ s'.active := fun hh => hic (hsub hh)
        simp [dampedMatrix,realBlock,hic,hn]
    · simp [col,h'.2.1 k j (Or.inl hk)]
  rw [map_sub,PiLp.sub_apply,hmul,equation h' j hj,equation h j (hsub hj),sub_self]

end Anderson.Sweep.Change
