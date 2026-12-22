module

public import General.Homogeneous

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial contraction, diagonal fixed point and fourth-row reserve
for the actual random one-port matrix. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Scales Sweep AndersonAC OAI.Anderson Matrix
open scoped Matrix.Norms.L2Operator

variable {α : Type} [MeasurableSpace α] {d m : ℕ} {P : Law} {p : ℝ} (W : Split P p)
variable (Q : Measure α) [IsProbabilityMeasure Q]

theorem Start.contraction {E t c C : ℝ} {r : ℂ} {G : S45.CMat (Torus d m)}
    (h : Start d m E t c C r G) :
    ‖Blueprint.entrywiseSquare ((Real.sqrt t : ℂ) • G)‖ ≤ 1 / 3 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact h.kernel.trans (by norm_num)

theorem start_bounds {g E c C A : ℝ} {r : ℂ} {G : S45.CMat (Torus d m)}
    (hg : 0 < g) (hc : 0 < c) (hC : C ≤ A) (ha : 1/c ≤ A)
    (h : Start d m E (initial g m) c C r G) :
    ∀ᵐ ω ∂W.random Q (Torus d m), ∃ D : Sweep.Data (Torus d m),
      D.B = W.physical d m g ω - (E:ℂ) • 1 ∧ D.r = (fun _ => r) ∧ D.t = initial g m ∧
      D.ξ = (fun i => g * W.sample (ω.2 i)) ∧ D.p = c ∧
      D.initialState.g = G ∧ D.Broad A ∧ D.Ready ∧ ‖D.initialState.K D.t‖ ≤ 1 / 3 := by
  filter_upwards [W.sweep_data Q (d := d) (m := m) hg E (fun _ => r) hc
    (fun _ => h.lower)] with ω hw
  obtain ⟨D,hB,hr,ht,hv,hp⟩ := hw
  have hi : Blueprint.twoSidedInverse (homogeneous d m E D.t r) G := by
    rw [ht]
    exact h.inverse
  obtain ⟨hl,he⟩ := W.initial_entries ω D hB hv hr hi
  refine ⟨D,hB,hr,ht,hv,hp,he,?_,⟨?_,?_⟩,?_⟩
  · intro i
    rw [hr]
    have hA := lt_of_lt_of_le (by positivity : 0 < (1:ℝ)/c) ha
    refine ⟨h.bounded.trans hC,le_trans ?_ h.lower⟩
    rw [div_le_iff₀ hA]
    rw [div_le_iff₀ hc] at ha
    rwa [mul_comm]
  · intro i
    rw [hl,hr]
    exact h.fixed i
  · intro i
    rw [S45.State.fourthRow,S45.State.h,he,ht]
    simp only [Matrix.smul_apply,smul_eq_mul]
    refine (h.fourth i).trans ?_
    have ht' : 0 < initial g m := ht ▸ D.ht
    exact mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/10 ≤ 3/4)
      (Real.rpow_nonneg ht'.le _)
  · rw [S45.State.K,S45.State.h,he,ht]
    exact h.contraction

theorem initial_volume {g C : ℝ} (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hC : 1 ≤ C)
    (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m) (ht : initial g m ≤ 1) :
    1 / (Fintype.card (Torus d m) : ℝ) ≤
      C * S45.power (initial g m) (1 + S45.delta + S45.kappa) := by
  have hi : 0 < initial g m := by unfold initial height; positivity
  have ha := (depth_bracket hg hs).2
  have h1 : 1 / (4:ℝ)^(startDepth g+1) ≤ initial g m := by
    refine le_trans ?_ (show g^2 ≤ initial g m from le_add_of_nonneg_right
      (by unfold height; positivity))
    rw [one_div]
    exact (inv_le_comm₀ (by positivity) (by positivity)).mpr ha.le
  have hh : 2*(startDepth g+1) ≤ 20*m*d :=
    le_trans (by omega : 2*(startDepth g+1) ≤ 20*m) (Nat.le_mul_of_pos_right _ hd)
  calc
    _ ≤ (1 / (4:ℝ)^(startDepth g+1))^2 := by
      rw [torus_card,sideLength,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,
        ← pow_mul,← pow_mul]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    _ ≤ (initial g m)^2 := pow_le_pow_left₀ (by positivity) h1 2
    _ ≤ S45.power (initial g m) (1 + S45.delta + S45.kappa) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hi ht (by norm_num [S45.delta,S45.kappa])
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hi.le _) hC

end Anderson.Split
