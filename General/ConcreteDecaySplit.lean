module

public import General.ConcreteDecayCT
public import General.ConcreteContinuationCore
public import General.PhysicalShell

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Port estimates at every prefix of a sweep with a reserve.
Only the direct-hopping invariant and terminal metric from the start
of the sweep are needed. Neither depends on the new increments. -/
noncomputable section
set_option autoImplicit false
namespace Anderson.Sweep.SplitSweep.Physical
open AndersonAC AndersonAC.S78 Scheduling

variable {d m : ℕ} {A : Finset (Torus d m)} {D : SplitSweep A} {C : ℝ}

/-- Reserve damping controls the unlifted inverse on every active site. -/
theorem base_decay (h : D.Physical C) (hm : 0 < m) (ht1 : D.t ≤ 1) (hS : CT.Hops A D.S)
    (R : Finset A) (i k : A) :
    ‖(Real.sqrt D.t : ℂ) * (D.full R)⁻¹ i k‖ ≤
      (4 / (3 * (1/(4*C)))) / Real.sqrt D.t *
      Real.exp (-(SolS6.localizationRate d (1/(4*C))) * D.t *
        terminalDistance (nnGraph d m) Aᶜ i k) := by
  have hc : 0 < C := zero_lt_one.trans_le h.constant
  refine CT.active_decay A D.S h.symmetric h.hermitian hS (D.scale R) (D.offset R)
    hm h.ht ht1 (by positivity : 0 < 1 / (4 * C)) ?_ i k
  intro l
  have hm' : 1/4 ≤ D.mass R l := by
    unfold mass
    split
    · norm_num
    · exact h.range.1
  rw [scale, Complex.im_ofReal_mul]
  calc
    1 / (4*C) = (1/4) * (1/C) := by ring
    _ ≤ _ := mul_le_mul hm' (h.broad l).2 (by positivity) (by linarith)

theorem weight_norm (h : D.Physical C) (b : Bool) : ‖(D.weight b : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [(h.weight_bounds b).2],by nlinarith [(h.weight_bounds b).2]⟩

/-- Deleting some ordinary ports leaves the same terminal set for
Combes–Thomas. No comparison of the two weights with each other is needed. -/
theorem port_decay (h : D.Physical C) (hm : 0 < m) (ht1 : D.t ≤ 1) (hS : CT.Hops A D.S)
    (R : Finset A) (i k : (D.live R).live) :
    ‖((D.live R).state D.ref).h D.t i k‖ ≤
      (4 / (3 * (1/(4*C)))) / Real.sqrt D.t *
      Real.exp (-(SolS6.localizationRate d (1/(4*C))) * D.t *
        terminalDistance (nnGraph d m) Aᶜ i.val.1 k.val.1) := by
  change ‖(Real.sqrt D.t : ℂ) * (D.live R).g i.val k.val‖ ≤ _
  rw [D.entry i.property k.property, ← mul_assoc, mul_comm (Real.sqrt D.t : ℂ),
    mul_assoc]
  refine le_trans ?_ (h.base_decay hm ht1 hS R i.val.1 k.val.1)
  rw [norm_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_mul (h.weight_norm _) (h.weight_norm _) (norm_nonneg _) zero_le_one).trans
      (by norm_num))

/-- The same prefactor and physical distance rate work at every prefix,
with constants depending just on the dimension and broadness. -/
theorem port_far_bound (d : ℕ) {C : ℝ} (hc : 1 ≤ C) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∀ {m : ℕ} {A : Finset (Torus d m)} {D : SplitSweep A},
      D.Physical C → 0 < m → D.t ≤ 1 → CT.Hops A D.S →
      (∀ a b, physicalDistance d m a b / 2 - D.t ^ (-1.03 : ℝ) ≤
        terminalDistance (nnGraph d m) (Finset.univ \ A) a b) →
      ∀ R : Finset A, ∀ i k : (D.live R).live,
        H * S45.power D.t (-2) < physicalDistance d m i.val.1 k.val.1 →
        ‖((D.live R).state D.ref).h D.t i k‖ ≤ H / Real.sqrt D.t *
          Real.exp (-D.t * physicalDistance d m i.val.1 k.val.1 / H) := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  let c := 1 / (4*C)
  let a := SolS6.localizationRate d c
  have ha : 0 < a := (SolS6.localization_rate_bound d c (by unfold c; positivity)).1
  refine ⟨max 4 (max (4/a) (4 / (3*c))),
    (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _), ?_⟩
  intro H hH m A D h hm ht1 hS hmet R i k hfar
  obtain ⟨h4,hRate,hK⟩ := (show 4 ≤ H ∧ 4/a ≤ H ∧ 4/(3*c) ≤ H by
    simpa only [max_le_iff] using hH)
  have hH' : 0 < H := by linarith
  have ht := h.ht
  let u := i.val.1.val
  let v := k.val.1.val
  let coll := terminalDistance (nnGraph d m) Aᶜ u v
  have hle : physicalDistance d m u v ≤ 4 * coll := by
    have hu : D.t ^ (-1.03 : ℝ) ≤ S45.power D.t (-2) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
    have hmet' : physicalDistance d m u v / 2 - D.t ^ (-1.03 : ℝ) ≤ coll := by
      simpa only [coll, Finset.compl_eq_univ_sdiff] using hmet u v
    have hr := mul_le_mul_of_nonneg_right h4
      (show 0 ≤ S45.power D.t (-2) from Real.rpow_nonneg ht.le _)
    change H * S45.power D.t (-2) < physicalDistance d m u v at hfar
    linarith
  have hcoef := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hRate)
    (show 0 ≤ coll from AgentS78Geo.terminalDistance_nonneg _ _ _ _)
  have hdec := mul_le_mul_of_nonneg_left (hle.trans hcoef) ht.le
  refine (h.port_decay hm ht1 hS R i k).trans
    (mul_le_mul (div_le_div_of_nonneg_right hK (Real.sqrt_nonneg _))
      (Real.exp_le_exp.mpr ((le_div_iff₀ hH').mpr ?_)) (Real.exp_nonneg _) (by positivity))
  change -a * D.t * coll * H ≤ -D.t * physicalDistance d m u v
  linarith

/-- Each underlying site contributes exactly two labels before deletions.
Restricting to an arbitrary surviving set only decreases shell sums. -/
theorem port_shell (d : ℕ) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∀ m : ℕ, ∀ A : Finset (Torus d m),
      S45.ShellBounds d H (fun x y : A × Bool => physicalDistance d m x.1 y.1) := by
  obtain ⟨B,hB,hshell⟩ := physical_shell d
  refine ⟨2 * B, by linarith, ?_⟩
  intro H hH m A
  have hs := hshell (H/2) (by linarith) m
  have aux (f : Torus d m → ℝ) (hf : ∀ i, 0 ≤ f i) {y : ℝ}
      (hy : ∑ i, f i ≤ H/2 * y) : (∑ i : A × Bool, f i.1.val) ≤ H * y := by
    have hsub : (∑ i : A, f i.val) ≤ ∑ i, f i := by
      rw [← Finset.sum_subtype A (by intro i; rfl) f]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => hf i)
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Finset.sum_add_distrib]
    linarith
  refine ⟨fun i j => hs.nonneg _ _, fun i j => hs.symmetric _ _,
    fun i j k => hs.triangle _ _ _, fun i => hs.self _, ?_, ?_⟩
  · intro u hu hu' i
    exact aux (fun j => Real.exp (-u * physicalDistance d m i.1 j))
      (fun _ => Real.exp_nonneg _) (hs.count u hu hu' i.1)
  · intro u hu hu' i
    exact aux (fun j => physicalDistance d m i.1 j ^ 2 *
      Real.exp (-u * physicalDistance d m i.1 j))
      (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (hs.second u hu hu' i.1)

end Anderson.Sweep.SplitSweep.Physical
