module

public import General.ConcreteProgram
public import General.ConcreteProgramKernel

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional estimates for clearing jobs. Unlike an ordinary or final
shuffle, a clearing may choose its next pivot from the whole current
matrix. Its input here is a bound at entry to the stopped trial, possibly
under a different history on each positive-probability branch. Earlier
events need only have representatives on that branch. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set Function AndersonAC AndersonAC.S78 History
open scoped ENNReal
set_option maxHeartbeats 1500000

theorem conditional_joint {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : MeasurableSpace Ω} (hM : M ≤ mΩ)
    {A F : Set Ω} (hA : MeasurableSet[M] A) (hF : MeasurableSet[mΩ] F) {b : ℝ}
    (h : ∀ᵐ ω ∂μ, μ[F.indicator (fun _ => (1:ℝ)) | M] ω ≤ b) :
    μ.real (A ∩ F) ≤ μ.real A * b := by
  let f := F.indicator (fun _ => (1:ℝ))
  have hi : Integrable f μ := (integrable_const _).indicator hF
  have hh : (∫ ω in A, μ[f | M] ω ∂μ) ≤ ∫ _ in A, b ∂μ :=
    integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
      (ae_restrict_of_ae h)
  rw [setIntegral_condExp hM hi hA] at hh
  unfold f at hh
  rwa [setIntegral_indicator hF,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    mul_one] at hh

theorem heat_rate {t r c : ℝ} {j : ℕ} (ht : 0 < t) (hu : t ≤ 2/(4:ℝ)^j)
    (hj : 2 ≤ j) (hr : 0 < r) (hc : 2*c ≤ r) :
    Real.exp (-(t ^ (-r))) ≤ birthBound c j := by
  have hv : (4:ℝ)^(j-1) ≤ t⁻¹ := by
    rw [← one_div,le_div_iff₀ ht]
    have he : (4:ℝ)^j = 4^(j-1)*4 := by
      conv_lhs => rw [show j = (j-1)+1 by omega,pow_succ]
    have hf := (le_div_iff₀ (by positivity : 0 < (4:ℝ)^j)).mp hu
    rw [he] at hf
    linarith
  have ha : (j:ℝ) ≤ 2*((j-1:ℕ):ℝ) := by
    exact_mod_cast (show j ≤ 2*(j-1) by omega)
  have he : c*(j:ℝ) ≤ ((j-1:ℕ):ℝ)*r := by
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_right ha hr.le]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) he).trans ?_
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4),Real.rpow_natCast,
    Real.rpow_neg ht.le,← Real.inv_rpow ht.le]
  exact Real.rpow_le_rpow (by positivity) hv hr.le

variable {P : Law} {d m : ℕ} {g H C r : ℝ} (W : Split P (rarity d))
variable (J : Journal d m)

abbrev ambient (d m : ℕ) := (inferInstance : MeasurableSpace (Sample d m))

theorem conditioned_joint {R A A' F Y : Set (Sample d m)}
    (hR : MeasurableSet R) (hp : 0 < (W.random (ranks capacity) _).real R)
    {M : MeasurableSpace (Sample d m)} (hM : M ≤ ambient d m)
    (hA : MeasurableSet[M] A') (he : R ∩ A = R ∩ A') (hY : MeasurableSet[ambient d m] Y)
    (hc : R ∩ F ⊆ Y) {b : ℝ}
    (h : ∀ᵐ ω ∂W.conditioned (ranks capacity) R,
      (W.conditioned (ranks capacity) R)[Y.indicator (fun _ => (1:ℝ)) | M] ω ≤ b) :
    (W.random (ranks capacity) _).real ((R ∩ A) ∩ F) ≤
      (W.random (ranks capacity) _).real (R ∩ A) * b := by
  let : MeasurableSpace (Sample d m) := ambient d m
  have := W.conditioned_prob (ranks capacity) hp
  have hh := conditional_joint _ hM hA hY h
  rw [conditioned,measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
    measureReal_restrict_apply' hR,measureReal_restrict_apply' hR,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),mul_assoc] at hh
  have hh' := (mul_le_mul_iff_right₀ (inv_pos.mpr hp)).mp hh
  rw [he,Set.inter_comm R A']
  refine (measureReal_mono ?_).trans hh'
  intro ω hω
  exact ⟨⟨hω.1.1,hc ⟨hω.1.2,hω.2⟩⟩,hω.1.2⟩

/-- Each heat-trial outcome covers the actual failure on its entry
branch. The earlier filtration is compared only on that branch. -/
def heat (g r : ℝ) (i : ℕ) : Prop :=
  let a := decode d m i
  a.1.2 = 1 ∧ startDepth g ≤ a.1.1 ∧ 2*a.1.1 ≤ m ∧
  ∃ (K : Type) (_ : Countable K) (R : K → Set (Sample d m)),
    (∀ k, MeasurableSet (R k)) ∧ Pairwise (Disjoint on R) ∧
    J.event a ⊆ ⋃ k, R k ∧
    ∀ k, 0 < (W.random (ranks capacity) _).real (R k) →
      ∃ (M : MeasurableSpace (Sample d m)) (Y : Set (Sample d m)),
        M ≤ ambient d m ∧
        (∀ A, MeasurableSet[MeasurableSpace.generateFrom (J.seen g i)] A →
          ∃ D, MeasurableSet[M] D ∧ R k ∩ A = R k ∩ D) ∧
        MeasurableSet[ambient d m] Y ∧ R k ∩ J.event a ⊆ Y ∧
        ∀ᵐ ω ∂W.conditioned (ranks capacity) (R k),
          (W.conditioned (ranks capacity) (R k))[Y.indicator (fun _ => (1:ℝ)) | M] ω ≤
            Real.exp (-(level g a.1.1 m ^ (-r)))

theorem heat_bound {i : ℕ} (hg : 0 < g) (hs : g ≤ 1) (hn : 2 ≤ startDepth g)
    (hr : 0 < r) {c : ℝ} (hc : 2*c ≤ r) (h : heat W J g r i)
    (A : Set (Sample d m)) (hA : MeasurableSet[(J.process g).history i] A) :
    (W.random (ranks capacity) _).real (A ∩ (J.process g).event i) ≤
      (W.random (ranks capacity) _).real A * birthBound c ((J.process g).scale i) := by
  obtain ⟨_,hj,hm,K,hK,R,hR,hd,hcover,hcell⟩ := h
  let j := (decode d m i).1.1
  let : Countable K := hK
  have hA' := (J.process g).history.le i _ hA
  apply parts_bound (Real.exp_pos _).le (fun k => R k ∩ A) (fun k => (hR k).inter hA')
  · intro l k hlk
    exact (hd hlk).mono inter_subset_left inter_subset_left
  · exact iUnion_subset fun _ => inter_subset_right
  · intro ω hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hw.2)
    exact mem_iUnion.mpr ⟨k,⟨hk,hw.1⟩,hw.2⟩
  · intro k
    by_cases hp : 0 < (W.random (ranks capacity) _).real (R k)
    · obtain ⟨M,Y,hM,hA'',hY,hcov,hb⟩ := hcell k hp
      obtain ⟨A',hm',he⟩ := hA'' A hA
      refine (conditioned_joint W (hR k) hp hM hm' he hY hcov hb).trans
        (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
      exact heat_rate (level_pos hg _ _) (level_upper hg hs hj (by omega)) (hn.trans hj) hr hc
    · exact (measureReal_mono (inter_subset_left.trans inter_subset_left)).trans
        (le_trans (not_lt.mp hp) (mul_nonneg measureReal_nonneg (Real.exp_pos _).le))

theorem cell_branches {i : ℕ} (h : J.cells W g H i)
    (U : Set (Sample d m)) (hu : MeasurableSet[(J.process g).history i] U) :
    Branches W (2*d) H g ((J.process g).scale i) U ((J.process g).event i) := by
  obtain ⟨K,hK,R,hR,hd,hcover,hcell⟩ := h
  have hm := (J.process g).history.le i _ hu
  refine ⟨K,hK,fun k => R k ∩ U,fun k => (hR k).inter hm,?_,?_,?_,?_⟩
  · intro l k hlk
    exact (hd hlk).mono inter_subset_left inter_subset_left
  · exact iUnion_subset fun _ => inter_subset_right
  · intro ω hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hw.2)
    exact mem_iUnion.mpr ⟨k,⟨hk,hw.1⟩,hw.2⟩
  · intro k hp
    obtain ⟨T,ht,hf⟩ := hcell k (hp.trans_le (measureReal_mono inter_subset_left))
    exact ⟨T.restrictTo (J.past_on_branch g i T.retained ht hf hu)⟩

end Anderson.Scheduling.Schedule.Replay
