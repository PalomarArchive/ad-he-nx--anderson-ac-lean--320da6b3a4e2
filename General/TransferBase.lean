module

public import AndersonAC.S45.OverlapLemmas
public import General.TransferShift

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu, LocalTransferProof and LocalTransferLProof,
   Apache 2.0. This variant works on arbitrary finite index types and
   concludes the four ambient estimates, with no reserve requirement. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve
open Matrix AndersonAC.S45
open scoped Matrix.Norms.L2Operator BigOperators

/-- Generic smallness of a positive power. -/
theorem power_small {e a : ℝ} (he : 0 < e) (ha : 0 < a) :
    ∃ t0 > 0, ∀ t, 0 < t → t < t0 → power t e < a := by
  refine ⟨a ^ (1 / e), Real.rpow_pos_of_pos ha _, fun t ht htt => ?_⟩
  have h := Real.rpow_lt_rpow ht.le htt he
  unfold power
  rwa [← Real.rpow_mul ha.le, one_div_mul_cancel (ne_of_gt he), Real.rpow_one] at h

def LocalTransferL : Prop :=
  ∀ (d : ℕ) (C c : ℝ), 1 ≤ C → 0 < c →
    ∃ C' > 0, ∃ t0 > 0, ∀ (U V : Type) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] (t b θ : ℝ)
    (dist : U → U → ℝ) (r : U → ℂ) (res : Finset (U))
    (cover : TileCover (P := U) (I := V) d t b C dist)
    (q : Sequence (U)) (blocks : Fin cover.count → Finset ℕ) (D0 : RMat (U)),
    0 < t → t < t0 → 0 < b → b ≤ t → 1 / 4 ≤ θ → θ ≤ 5 / 8 →
    ShellBounds d C dist → q.wellFormed t r → (q.state 0).live = Finset.univ →
    (∀ k < q.length, ∃! T, k ∈ blocks T) → (∀ T, blocks T ⊆ Finset.range q.length) →
    (∀ k < q.length, ∀ x, q.pivot k = some x → ∀ T, k ∈ blocks T → x ∈ cover.tile T) →
    (∀ k l, k < q.length → l < q.length → ∀ x y,
      q.pivot k = some x → q.pivot l = some y → cover.site x = cover.site y → k = l) →
    TraceTails q t C c r res dist →
    (∀ k < q.length, (q.stepL t r k).IsSymm ∧ q.stepL t r k *ᵥ (fun _ => 1) = 0) →
    formComparable (qform D0) (spatialEnergy cover.site b cover.energy) C →
    (∀ i, (q.state 0).ambientLag t r i = 0) →
    (∀ i, ((q.state 0).ambient r).fourthRow t Finset.univ i ≤ 3 / 4 * rowCap t) →
    (∀ i ∈ res, ((q.state 0).ambient r).fourthRow t res i ≤ θ^2 * rowCap t) →
    (∀ T, localBudget cover T (q.Jrecord t r (blocks T)) (q.Lrecord t r (blocks T))
      (q.lagRecord t r (blocks T)) (q.rowRecord t r Finset.univ (blocks T))
      (q.rowRecord t r res (blocks T))) →
    formAbsLe (qform (q.Lrecord t r (Finset.range q.length))) (qform D0)
      (C' * power t (delta / 8))
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Schur test: `‖M‖² ≤ (max row sum)(max column sum)` of absolute entries. -/
theorem norm_le_schur_test (M : CMat P) (R K : ℝ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hrow : ∀ i, (∑ j, ‖M i j‖) ≤ R) (hcol : ∀ j, (∑ i, ‖M i j‖) ≤ K) :
    ‖M‖ ≤ Real.sqrt (R * K) := by
  refine opNorm_le_of_sq M _ (Real.sqrt_nonneg _) fun x => ?_
  rw [Real.sq_sqrt (mul_nonneg hR hK)]
  have hi : ∀ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ R * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 := by
    intro i
    have h1 : ‖(M *ᵥ x) i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
      simp only [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp [norm_mul]
    have h2 : (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 ≤ (∑ j, ‖M i j‖) * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 := by
      -- weighted Cauchy–Schwarz
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt ‖M i j‖)
        (fun j => Real.sqrt ‖M i j‖ * ‖x j‖)
      have e1 : ∀ j, Real.sqrt ‖M i j‖ * (Real.sqrt ‖M i j‖ * ‖x j‖) = ‖M i j‖ * ‖x j‖ :=
        fun j => by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have e2 : ∀ j, Real.sqrt ‖M i j‖ ^ 2 = ‖M i j‖ := fun j => Real.sq_sqrt (norm_nonneg _)
      have e3 : ∀ j, (Real.sqrt ‖M i j‖ * ‖x j‖) ^ 2 = ‖M i j‖ * ‖x j‖ ^ 2 :=
        fun j => by rw [mul_pow, e2]
      simp only [e1, e2, e3] at hcs
      exact hcs
    calc ‖(M *ᵥ x) i‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ j, ‖M i j‖) * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 := h2
      _ ≤ R * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun _ _ => by positivity)
  calc (∑ i, ‖(M *ᵥ x) i‖ ^ 2) ≤ ∑ i, R * ∑ j, ‖M i j‖ * ‖x j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hi i
    _ = R * ∑ j, (∑ i, ‖M i j‖) * ‖x j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ ≤ R * ∑ j, K * ‖x j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hR
    _ = R * K * ∑ j, ‖x j‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-! ### Bookkeeping over blocks and distinct pivots -/

theorem partition_sum {ι M : Type*} [Fintype ι] [AddCommMonoid M] (len : ℕ)
    (blocks : ι → Finset ℕ) (hb : ∀ k < len, ∃! T, k ∈ blocks T)
    (hsub : ∀ T, blocks T ⊆ Finset.range len) (g : ℕ → M) :
    (∑ T, ∑ k ∈ blocks T, g k) = ∑ k ∈ Finset.range len, g k := by
  classical
  have h1 : ∀ T, (∑ k ∈ blocks T, g k) = ∑ k ∈ Finset.range len, if k ∈ blocks T then g k else 0 :=
    fun T => by rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter,
      Finset.mem_range]; exact ⟨fun h => ⟨Finset.mem_range.1 (hsub T h), h⟩, fun h => h.2⟩
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨T, hT, huniq⟩ := hb k (Finset.mem_range.1 hk)
  rw [Finset.sum_eq_single T]
  · simp [hT]
  · intro T' _ hT'; rw [if_neg]; exact fun h => hT' (huniq T' h)
  · simp

theorem pivot_sum (len : ℕ) (pv : ℕ → Option P)
    (hinj : ∀ k l, k < len → l < len → ∀ x, pv k = some x → pv l = some x → k = l)
    (f : P → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ k ∈ Finset.range len, (pv k).elim 0 f) ≤ ∑ x, f x := by
  classical
  have h1 : ∀ k, (pv k).elim 0 f = ∑ x, if pv k = some x then f x else 0 := by
    intro k
    cases h : pv k with
    | none => simp
    | some y => simp [Finset.sum_ite_eq']
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.range len).filter fun k => pv k = some x).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    exact hinj a b ha.1 hb.1 x ha.2 hb.2
  have : (((Finset.range len).filter fun k => pv k = some x).card : ℝ) ≤ 1 := by exact_mod_cast hc
  nlinarith [hf x]

theorem exp_far {u R d : ℝ} (hu : 0 ≤ u) (hd : R ≤ d) :
    Real.exp (-(2 * u) * d) ≤ Real.exp (-u * R) * Real.exp (-u * d) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith

/-- Scalar records: bounded overlap of the local budgets plus far tails. -/
theorem scalar_transfer {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] (len : ℕ)
    (pv : ℕ → Option P)
    (hinj : ∀ k l, k < len → l < len → ∀ x, pv k = some x → pv l = some x → k = l)
    (blocks : ι → Finset ℕ) (hb : ∀ k < len, ∃! T, k ∈ blocks T)
    (hsub : ∀ T, blocks T ⊆ Finset.range len) (inner tile : ι → Finset P)
    (dist : P → P → ℝ) (Cov β A u R : ℝ) (hu : 0 ≤ u) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hov : ∀ i, ((Finset.univ.filter fun T => i ∈ inner T).card : ℝ) ≤ Cov)
    (htile : ∀ k < len, ∀ x, pv k = some x → ∀ T, k ∈ blocks T → x ∈ tile T)
    (hbuf : ∀ T, ∀ x ∈ tile T, ∀ i, i ∉ inner T → R ≤ dist i x)
    (s : ℕ → P → E) (hnone : ∀ k < len, pv k = none → s k = 0)
    (htail : ∀ k < len, ∀ x, pv k = some x → ∀ i,
      ‖s k i‖ ≤ A * Real.exp (-(2 * u) * dist i x))
    (hbud : ∀ T, ∀ i ∈ inner T, ‖∑ k ∈ blocks T, s k i‖ ≤ β) (i : P) :
    ‖∑ k ∈ Finset.range len, s k i‖ ≤
      Cov * β + A * Real.exp (-u * R) * ∑ x, Real.exp (-u * dist i x) := by
  classical
  rw [← partition_sum len blocks hb hsub (fun k => s k i),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T => i ∈ inner T)]
  set F := Finset.univ.filter fun T => i ∈ inner T
  have h1 : ‖∑ T ∈ F, ∑ k ∈ blocks T, s k i‖ ≤ Cov * β := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ T ∈ F, ‖∑ k ∈ blocks T, s k i‖) ≤ ∑ T ∈ F, β :=
          Finset.sum_le_sum fun T hT => hbud T i (Finset.mem_filter.1 hT).2
      _ = F.card * β := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Cov * β := mul_le_mul_of_nonneg_right (hov i) hβ
  set g : ℕ → ℝ := fun k => A * Real.exp (-u * R) * (pv k).elim 0 (fun x => Real.exp (-u * dist i x))
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; cases pv k <;> simp <;> positivity
  have hkey : ∀ T, T ∉ F → ∀ k ∈ blocks T, ‖s k i‖ ≤ g k := by
    intro T hT k hk
    have hkl : k < len := Finset.mem_range.1 (hsub T hk)
    have hiT : i ∉ inner T := fun h => hT (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    cases hpv : pv k with
    | none => rw [hnone k hkl hpv]; simp [g, hpv]
    | some x =>
      have hx := htile k hkl x hpv T hk
      have hd := hbuf T x hx i hiT
      calc ‖s k i‖ ≤ A * Real.exp (-(2 * u) * dist i x) := htail k hkl x hpv i
        _ ≤ A * (Real.exp (-u * R) * Real.exp (-u * dist i x)) :=
            mul_le_mul_of_nonneg_left (exp_far hu hd) hA
        _ = g k := by simp [g, hpv]; ring
  have h2 : ‖∑ T ∈ Finset.univ.filter (fun T => ¬ i ∈ inner T), ∑ k ∈ blocks T, s k i‖ ≤
      A * Real.exp (-u * R) * ∑ x, Real.exp (-u * dist i x) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ T ∈ Finset.univ.filter (fun T => ¬ i ∈ inner T), ‖∑ k ∈ blocks T, s k i‖)
        ≤ ∑ T ∈ Finset.univ.filter (fun T => ¬ i ∈ inner T), ∑ k ∈ blocks T, g k := by
          refine Finset.sum_le_sum fun T hT => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k hk => hkey T ?_ k hk)
          intro hF; exact (Finset.mem_filter.1 hT).2 (Finset.mem_filter.1 hF).2
      _ ≤ ∑ T, ∑ k ∈ blocks T, g k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun T _ _ => Finset.sum_nonneg fun k _ => hg0 k
      _ = ∑ k ∈ Finset.range len, g k := partition_sum len blocks hb hsub g
      _ = A * Real.exp (-u * R) *
            ∑ k ∈ Finset.range len, (pv k).elim 0 (fun x => Real.exp (-u * dist i x)) := by
          rw [Finset.mul_sum]
      _ ≤ A * Real.exp (-u * R) * ∑ x, Real.exp (-u * dist i x) :=
          mul_le_mul_of_nonneg_left (pivot_sum len pv hinj _ fun x => (Real.exp_pos _).le)
            (by positivity)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)


end AndersonAC.AgentS45.NoReserve
