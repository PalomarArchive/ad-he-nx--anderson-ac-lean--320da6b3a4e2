module

public import General.ConcreteContinuationEnergy
public import General.PortForms

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The two ports at each active site share the same spatial potential.
The weighted sum of squared residuals splits exactly into the squared
residual of the average and the weighted variance. This lets us transport
both form comparisons without changing the spatial scale. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open AndersonAC AndersonAC.S45

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (D : SplitSweep I)

def variation (f : I × Bool → ℝ) :=
  ∑ x, D.portMap.weight x ^ 4 * (f x - D.portMap.average f x.1) ^ 2

def deviationCost (f : I × Bool → ℝ) :=
  ∑ x, (D.base Finset.univ).p x.1 ^ 2 * D.portMap.weight x ^ 4 *
    (f x - D.portMap.average f x.1) ^ 2

theorem variation_nonneg (f : I × Bool → ℝ) : 0 ≤ D.variation f :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem deviationCost_nonneg (f : I × Bool → ℝ) : 0 ≤ D.deviationCost f :=
  Finset.sum_nonneg fun _ _ => by positivity

namespace Physical
variable {D} {C : ℝ} (h : D.Physical C)
include h

theorem average_pair (f : I × Bool → ℝ) (i : I) :
    D.portMap.average f i = D.θ * f (i,true) + (1-D.θ) * f (i,false) := by
  unfold PortMap.average
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [portMap,h.weight_four,share]
  · intro j _ hj
    simp [portMap,hj]
  · simp

theorem split_variance (f : I × Bool → ℝ) (v : I → ℝ) :
    l2sq (fun i => D.portMap.average f i - v i) + D.variation f =
      ∑ x, D.portMap.weight x ^ 4 * (f x - v x.1)^2 := by
  unfold l2sq variation
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,Real.norm_eq_abs,sq_abs,h.average_pair]
  simp only [portMap,h.weight_four,share,Bool.false_eq_true,ite_true,ite_false]
  ring

theorem variation_bounds (f : I × Bool → ℝ) (v : I → ℝ) :
    l2sq (fun i => D.portMap.average f i - v i) + D.variation f ≤
      l2sq (fun x => f x - v x.1) ∧
    l2sq (fun x => f x - v x.1) ≤
      4 * (l2sq (fun i => D.portMap.average f i - v i) + D.variation f) := by
  rw [h.split_variance,Finset.mul_sum]
  simp only [l2sq,Real.norm_eq_abs,sq_abs]
  constructor
  · refine Finset.sum_le_sum fun x _ => ?_
    change D.weight x.2 ^ 4 * _ ≤ _
    rw [h.weight_four]
    exact mul_le_of_le_one_left (sq_nonneg _) ((h.share_bounds x.2).2.trans (by norm_num))
  · refine Finset.sum_le_sum fun x _ => ?_
    change _ ≤ 4 * (D.weight x.2 ^ 4 * _)
    rw [h.weight_four,← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [(h.share_bounds x.2).1])

theorem spatial_variation (site : I → V) {b : ℝ} (hb : 0 < b)
    {Λ : Form V} (hΛ : ∀ v, 0 ≤ Λ v) (f : I × Bool → ℝ) :
    let Q := spatialEnergy site b Λ (D.portMap.average f) + D.variation f
    let W := spatialEnergy (fun x : I × Bool => site x.1) b Λ f
    Q ≤ W ∧ W ≤ 4 * Q := by
  intro Q W
  constructor
  · apply le_csInf
    · exact ⟨_,f,0,by simp,rfl⟩
    rintro a ⟨α,v,he,rfl⟩
    have hu := spatial_upper site hb hΛ (D.portMap.average f)
      (fun i => D.portMap.average f i - v (site i)) v (by simp)
    have hsq := (h.variation_bounds f (fun i => v (site i))).1
    have heq : (fun x => f x - v (site x.1)) = α := funext fun x => sub_eq_iff_eq_add.mpr (he x)
    rw [heq] at hsq
    unfold Q
    linarith
  · have hh : W / 4 - D.variation f ≤ spatialEnergy site b Λ (D.portMap.average f) := by
      apply le_csInf
      · exact ⟨_,D.portMap.average f,0,by simp,rfl⟩
      rintro a ⟨α,v,he,rfl⟩
      have hu : W ≤ _ := spatial_upper (fun x : I × Bool => site x.1) hb hΛ f
        (fun x => f x - v (site x.1)) v (by simp)
      have hsq := (h.variation_bounds f (fun i => v (site i))).2
      have heq : (fun i => D.portMap.average f i - v (site i)) = α :=
        funext fun i => sub_eq_iff_eq_add.mpr (he i)
      rw [heq] at hsq
      linarith [div_nonneg (hΛ v) hb.le]
    unfold Q
    linarith

theorem fluctuation_bounds (f : I × Bool → ℝ) :
    D.variation f ≤ C^2 * D.deviationCost f ∧ D.deviationCost f ≤ C^2 * D.variation f := by
  have hc : 0 < C := zero_lt_one.trans_le h.constant
  unfold variation deviationCost
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply le_mul_of_one_le_left (by positivity)
    rw [← mul_pow]
    have hp : 1 ≤ C * (D.base Finset.univ).p x.1 := by
      rw [State.p,D.base_r]
      exact (div_le_iff₀' hc).mp (h.broad _).2
    exact one_le_pow₀ hp
  · refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (h.base_pos _).le
    rw [State.p,D.base_r]
    exact (Complex.im_le_norm _).trans (h.broad _).1

theorem lifted_comparable (hs : D.Start) (site : I → V) {b K H : ℝ} (hb : 0 < b)
    {Λ : Form V} (hΛ : ∀ v, 0 ≤ Λ v) (hK : 1 ≤ K) (hH : 4*(K+C^2) ≤ H)
    (hcomp : formComparable (qform ((D.base Finset.univ).D D.t)) (spatialEnergy site b Λ) K) :
    formComparable (qform (D.lifted.D D.t))
      (spatialEnergy (fun x : I × Bool => site x.1) b Λ) H := by
  intro f
  let Q := qform ((D.base Finset.univ).D D.t) (D.portMap.average f)
  let W := spatialEnergy site b Λ (D.portMap.average f)
  let U := spatialEnergy (fun x : I × Bool => site x.1) b Λ f
  have hq : qform (D.lifted.D D.t) f = Q + D.deviationCost f := by
    rw [D.lifted_eq]
    exact (AgentS45.duplication_algebraic _ _ _ h.mass_one hs.fixed).2.2.2.2 f
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hh : 0 < H := by nlinarith
  have hw : 0 ≤ W := by
    apply le_csInf
    · exact ⟨_,D.portMap.average f,0,by simp,rfl⟩
    rintro a ⟨α,v,_,rfl⟩
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (div_nonneg (hΛ v) hb.le)
  have hlo : W ≤ K * Q := (div_le_iff₀' hk).mp (hcomp _).1
  have hhi : Q ≤ K * W := (hcomp _).2
  have hq0 : 0 ≤ Q := (div_nonneg hw hk.le).trans (hcomp _).1
  obtain ⟨hs₁,hs₂⟩ : W + D.variation f ≤ U ∧ U ≤ 4 * (W + D.variation f) :=
    h.spatial_variation site hb hΛ f
  obtain ⟨hf₁,hf₂⟩ := h.fluctuation_bounds f
  have hv := D.variation_nonneg f
  have hd := D.deviationCost_nonneg f
  rw [hq]
  constructor
  · rw [div_le_iff₀' hh]
    refine hs₂.trans ((mul_le_mul_of_nonneg_left (add_le_add hlo hf₁) (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) hq0)
      (mul_le_mul_of_nonneg_right (by nlinarith) hd)
  · refine (add_le_add hhi hf₂).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs₁ hh.le)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) hw)
      (mul_le_mul_of_nonneg_right (by nlinarith) hv)

end Physical
end Anderson.Sweep.SplitSweep
