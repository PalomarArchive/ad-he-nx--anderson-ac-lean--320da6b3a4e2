module

public import General.ConcreteTraceSource

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The terminal correction commutes with the distance weight. The
restriction to old active sites retains the lattice degree bound. -/
noncomputable section
namespace Anderson.Sweep.Change
open AndersonAC S78 S6 AgentS78Geo Scheduling
variable {d m : ℕ} {E t c : ℝ} {r : Torus d m → ℂ}
  {p : Potential (Torus d m)} {s s' : Endpoint (Torus d m)}

def activeHop (s : Endpoint (Torus d m)) : Matrix (Torus d m) (Torus d m) ℝ :=
  fun i j => if i ∈ s.active ∧ j ∈ s.active then CT.hopMatrix d m i j else 0

theorem hop_symm (s : Endpoint (Torus d m)) : (activeHop s).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [activeHop,and_comm (a := j ∈ s.active) (b := i ∈ s.active),
    CT.hopMatrix_symm.apply i j]

theorem hop_ne (s : Endpoint (Torus d m)) (i j : Torus d m) (h : activeHop s i j ≠ 0) :
    (nnGraph d m).Adj i j := by
  apply CT.hopMatrix_adj
  exact fun he => h (by simp [activeHop,he])

theorem terminal_hop (h : Positioned p E t s r)
    (i j : Torus d m) (hne : (realBlock s - activeHop s) i j ≠ 0) :
    dist s i j = 0 := by
  by_cases hij : i ∈ s.active ∧ j ∈ s.active
  · apply CT.schur_hops _ (grid_hop p E) s.active _
      (fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩) ⟨i,hij.1⟩ ⟨j,hij.2⟩
    change SolS78.activeSchur (Potential.grid p.V - (E:ℂ) • 1) s.active _ _ ≠ _
    rw [← h.matrix]
    change s.M i j ≠ (CT.hopMatrix d m i j : ℂ)
    intro he
    exact hne (by simp [realBlock,activeHop,hij,he])
  · exact False.elim (hne (by simp only [Matrix.sub_apply,realBlock,activeHop,ite_eq_right hij,
      sub_zero]))

theorem geometry (h : Positioned p E t s r) (s' : Endpoint (Torus d m)) (hm : 0 < m) :
    ExteriorGeometry d (radius s s') (dampedMatrix (realBlock s) t r)
      (0 : Matrix (Torus d m) (Torus d m) ℂ) t r := by
  have hg : (nnGraph d m).Connected := SolS78.nnGraph_connected_proof
  have hlip (i j) : |radius s s' i - radius s s' j| ≤ dist s i j := by
    have hh := distanceToCore_abs_sub_le (dist s) (terminalDistance_nonneg _ _)
      (terminalDistance_symm hg _) (terminalDistance_triangle hg _) (s.active \ s'.active) i j
    exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa using hh)
  refine ⟨fun _ => le_max_right _ _,⟨activeHop s,realBlock s - activeHop s,hop_symm s,
    (real_symm h.damped).sub (hop_symm s),by simp,?_,
    CT.card_filter_le_of_adj d CT.nnGraph_degree_le id Function.injective_id (activeHop s)
      (hop_ne s),?_,?_⟩,?_⟩
  · intro i j
    unfold activeHop
    split
    · exact CT.hopMatrix_abs_le hm _ _
    · norm_num
  · intro i j hij
    exact (hlip i j).trans (terminalDistance_adj_le_one _ _ (hop_ne s i j hij))
  · intro i j hij
    have hh := hlip i j
    rw [terminal_hop h i j hij] at hh
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  · rintro w ⟨v,rfl⟩ i _
    simp

theorem weighted (h : Positioned p E t s r) (h' : IsDampedEndpoint s' r t)
    (hsub : s'.active ⊆ s.active) (heq : FarRows s s') (hm : 0 < m)
    (hc : 0 < c) (hr : ∀ i, c ≤ (r i).im) (ht : 0 < t) (ht' : t ≤ 1)
    (i j : Torus d m) (hj : j ∈ s'.active) :
    ‖s'.g i j - s.g i j‖ ≤ 4/(t*c) * Real.exp (-(SolS6.localizationRate d c * t * radius s s' i)) := by
  let v := col s' j - col s j
  let x := SolS6.localizationRate d c * t * radius s s' i
  let M := exponentialWeight (SolS6.localizationRate d c) t (radius s s')
  have hw : ‖Matrix.toEuclideanLin M v‖ ≤ 2 * ‖v‖ :=
    CT.weighted_source ht ht' hc hr (geometry h s' hm) v (source h.damped h' hsub heq j hj)
  have hc' := PiLp.norm_apply_le (Matrix.toEuclideanLin M v) i
  have he : (Matrix.toEuclideanLin M v) i = (Real.exp x : ℂ) * (s'.g i j - s.g i j) := by
    rw [toEuclideanLin_apply']
    simp [M,exponentialWeight,Matrix.diagonal_apply,x,v,col]
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hc'
  have hn := (norm_sub_le (col s' j) (col s j)).trans
    (add_le_add (col_norm h' j hj ht hc hr) (col_norm h.damped j (hsub hj) ht hc hr))
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)]
  refine (hc'.trans hw).trans ?_
  exact (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Anderson.Sweep.Change
