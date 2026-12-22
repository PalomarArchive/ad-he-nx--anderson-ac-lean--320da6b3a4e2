module

public import General.TagRate

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The two tag tests at the starting depth and their geometric
consequences. The constants are independent of m and the energy. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set OAI.Anderson Filter Topology
open scoped ENNReal

theorem exp_tag_bound {R V l : ℕ} (hR : R ≤ V) (hV : V = 4^l)
    {b : ℝ} (hb : Real.log 5 + 2 * (l:ℝ) * Real.log 4 + b ≤ (R:ℝ) * Real.log 2) :
    (1/2:ℝ)^V + V * ((R:ℝ)+1) * (2 * (1/2:ℝ)^R) ≤ Real.exp (-b) := by
  have hVR : (R:ℝ) ≤ V := by exact_mod_cast hR
  have h₁ : 1 ≤ (V:ℝ) := by
    rw [hV,Nat.cast_pow,Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have he : 1 + 2*(V:ℝ)*(R+1) ≤ 5*(V:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hVR (Nat.cast_nonneg V : (0:ℝ) ≤ V)]
  have he' : (1/2:ℝ)^V ≤ (1/2:ℝ)^R :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hR
  calc
    _ ≤ (1 + 2*(V:ℝ)*(R+1)) * (1/2:ℝ)^R := by linarith
    _ ≤ (5 * (V:ℝ)^2) * (1/2:ℝ)^R := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by
      rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,
        hV, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,one_div,Real.log_inv]
      push_cast
      linarith

variable {P : Law} {d : ℕ} (W : Split P (rarity d))

theorem reach_pos (d : ℕ) {g : ℝ} (hg : 0 < g) (m : ℕ) : 0 < reach d g m := by
  apply Nat.ceil_pos.mpr
  unfold initial height
  positivity

theorem tag_test_uniform (hd : 1 ≤ d) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g < g₀ →
    ∀ (m : ℕ), 4*startDepth g ≤ m →
    ∀ (j : Label d), (tile m (4^(6*startDepth g)) j).Nonempty →
    ∀ (S : Finset (Torus d m)), Disjoint S (tile m (4^(6*startDepth g)) j) →
    ∀ (A : Set (Torus d m → Input)), Seen S A →
      (W.ensemble _).real (A ∩ tagFailure (tile m (4^(6*startDepth g)) j) (reach d g m)) ≤
      (W.ensemble _).real A * Real.exp (-(4:ℝ) ^ (tagExponent d * (startDepth g:ℝ))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_exponent hd)
  refine ⟨(4:ℝ)⁻¹ ^ (N+2),by positivity,?_⟩
  intro g hg hs m hm j hj S hS A hA
  have hn := depth_growth (N+2) hg hs.le
  have hs' : g ≤ 1 := hs.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hl := reach_lower hd hg hs' (show 2 ≤ startDepth g by omega) (m := m) (by omega)
  have hu := reach_upper hd hg hs' (show 2 ≤ startDepth g by omega) (m := m) (by omega)
  have hsize : (tile m (4^(6*startDepth g)) j).card = 4^(6*startDepth g*d) := by
    have hL : sideLength m = 4^(6*startDepth g) * 4^(20*m-6*startDepth g) := by
      rw [sideLength,← pow_add,Nat.add_sub_of_le (by omega)]
    rw [tile_size_of_mem hL (by positivity) hj,← pow_mul]
  have hR : reach d g m ≤ (tile m (4^(6*startDepth g)) j).card := by
    rw [hsize]
    exact (show reach d g m ≤ 4^(6*startDepth g) by omega).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hd))
  refine (W.first_test hd hS hA _).trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  rw [Real.rpow_mul_natCast (by norm_num)]
  exact exp_tag_bound hR hsize (hN _ (by omega) _ hl)

theorem start_geometry (hd : 1 ≤ d) {g : ℝ} (hg : 0 < g) (hs : g ≤ 1)
    (hn : 2 ≤ startDepth g) {m : ℕ} (hm : 4*startDepth g ≤ m)
    (I : Finset (Label d)) (ω : Torus d m → Input) (T : Finset (Torus d m))
    (h : TaggedPrefix (tile m (4^(6*startDepth g))) I ω T)
    (hpass : ∀ j ∈ I, ω ∉ tagFailure (tile m (4^(6*startDepth g)) j) (reach d g m)) :
    8 * T.card ≤ Fintype.card (Torus d m) ∧
    ∀ x y, (98/100:ℝ) * AndersonAC.S78.physicalDistance d m x y - reach d g m ≤
      AndersonAC.S78.terminalDistance (AndersonAC.S78.nnGraph d m) T x y := by
  refine prefix_geometry I ω T h (N := 4^(20*m-6*startDepth g)) ?_ (reach_pos d hg m)
    (reach_upper hd hg hs hn (by omega)) hpass AndersonAC.SolS78.nnGraph_connected_proof
  rw [sideLength,← pow_add,Nat.add_sub_of_le (by omega)]

end Anderson.Split
