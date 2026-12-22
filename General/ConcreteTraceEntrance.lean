module

public import General.ConcreteTraceInitial

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The comparison and entry estimates for the first ordinary sweep.
Adapted from Yao Xu, AgentS78/Comparators.lean (Apache 2.0). The coarse
and lower comparisons are unchanged by the widened diagonal allowance. -/
noncomputable section
namespace AndersonAC.AgentS78
open AndersonAC.S78
open Matrix

theorem initial_comparison_of_deletion {d m n₀ n : ℕ} {u cP CP cL CL C₀ : ℝ} (hm : 0 < m)
    (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1) (s : Endpoint (Torus d m)) (r : Torus d m → ℂ)
    (hD : IsDampedEndpoint s r (stageScale u n m)) (hne : s.active.Nonempty)
    (hcP : 0 < cP) (hcL : 0 < cL) (hCL : 0 ≤ CL) (hC₀ : 0 < C₀)
    (hSB : Anderson.Sweep.InitialBounds d m n₀ n u cP CP cL CL C₀ s r) :
    ∀ f, (max C₀ CL)⁻¹ * spatialEnergy (nnGraph d m) s.active (stageScale u n₀ m * stageScale u n m) f ≤
        endpointEnergy s r (stageScale u n m) f ∧
      endpointEnergy s r (stageScale u n m) f ≤
        (min cL (1 / (2 * (CP * CP))) / 2)⁻¹ *
          spatialEnergy (nnGraph d m) s.active (stageScale u n₀ m * stageScale u n m) f := by
  classical
  set t := stageScale u n m with ht
  have htpos : 0 < t := stageScale_pos' hu n m
  have hbpos : 0 < stageScale u n₀ m * t := mul_pos (stageScale_pos' hu n₀ m) htpos
  unfold Anderson.Sweep.InitialBounds at hSB
  dsimp only at hSB
  obtain ⟨hdiag, -, -, hker, -, -, hcomp⟩ := hSB
  have hp : ∀ i ∈ s.active, 0 ≤ (r i).im := fun i hi => hcP.le.trans (hdiag i hi).2.1
  have hCP : 0 < CP := hcP.trans_le ((hdiag _ hne.choose_spec).2.1.trans (hdiag _ hne.choose_spec).2.2.1)
  -- row bound K = CP²
  set e : s.active ≃ s.active := Equiv.refl _ with he
  obtain ⟨hsym, hward⟩ := ward_of_damped s r t htpos.le hD e
  have hzero := hD.2.1
  have hsymm : ∀ i j, ‖normalizedInverse s t i j‖ = ‖normalizedInverse s t j i‖ := by
    intro i j
    by_cases hi : i ∈ s.active
    · by_cases hj : j ∈ s.active
      · have hgs : s.g j i = s.g i j := congrFun (congrFun hsym ⟨i, hi⟩) ⟨j, hj⟩
        simp only [normalizedInverse, Matrix.smul_apply, smul_eq_mul, norm_mul]
        rw [hgs]
      · simp [normalizedInverse, hzero i j (Or.inr hj), hzero j i (Or.inl hj)]
    · simp [normalizedInverse, hzero i j (Or.inl hi), hzero j i (Or.inr hi)]
  have hrow : ∀ i ∈ s.active, (r i).im * ∑ j ∈ s.active, (r j).im * ‖normalizedInverse s t i j‖ ^ 2 ≤
      CP * CP := by
    intro i hi
    have hw := S45_ward_row (toS45 s r e) t hward ⟨i, hi⟩
    have hsum : ∑ j ∈ s.active, (r j).im * ‖normalizedInverse s t i j‖ ^ 2 = (r i).im := by
      rw [← Finset.sum_coe_sort s.active]
      refine Eq.trans ?_ (hw.symm.trans ?_)
      · rfl
      · simp only [AndersonAC.S45.State.q, toS45, he, Equiv.refl_apply]
        rw [(hdiag i hi).1]
    rw [hsum]
    have := (hdiag i hi).2.2.1
    nlinarith [hp i hi]
  have hK : 0 < CP * CP := mul_pos hCP hCP
  have hEle : ∀ f, endpointEnergy s r t f ≤ 2 * (CP * CP) * ∑ i ∈ s.active, f i ^ 2 := fun f =>
    wardEnergy_le_rows _ _ _ hp hsymm _ hrow f
  have hnn : ∀ f, 0 ≤ endpointEnergy s r t f := fun f => wardEnergy_nonneg _ _ hp _ f
  have hfr : AndersonAC.SolS78.FiniteRealForm s.active (endpointEnergy s r t) :=
    wardEnergy_finiteRealForm _ _ _
  have hΛ0 : ∀ y, 0 ≤ inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y := fun y =>
    inverseEnergy_nonneg_zero _ _ (by simp [gradientEnergy]) y
  have hW : ∀ y, neutral s.active y →
      (min cL (1 / (2 * (CP * CP))) / 2) * ((∑ i ∈ s.active, y i ^ 2) + (stageScale u n₀ m * t) *
          inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y) ≤
        inverseEnergy s.active (endpointEnergy s r t) y ∧
      inverseEnergy s.active (endpointEnergy s r t) y ≤
        max C₀ CL * ((∑ i ∈ s.active, y i ^ 2) + (stageScale u n₀ m * t) *
          inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y) := by
    intro y hy
    obtain ⟨c1, c2, -⟩ := hcomp y hy
    have hb := (AndersonAC.SolS78.finiteFormInput_proof _ s.active _ hfr hnn hker).1 y hy
    have hl2 := inverseEnergy_ge_l2 s.active _ (CP * CP) hK hEle y hb
    have hl2' : (1 / (2 * (CP * CP))) * (∑ i ∈ s.active, y i ^ 2) ≤
        inverseEnergy s.active (endpointEnergy s r t) y := by
      rw [one_div_mul_eq_div]; exact hl2
    exact wstar_comparison s.active _ _ y _ cL C₀ CL _ hbpos.le (hΛ0 y) hcL (by positivity)
      (by linarith [c1]) (by linarith [c2]) hl2' hC₀.le hCL
  have hmin : 0 < min cL (1 / (2 * (CP * CP))) / 2 := by
    have : 0 < min cL (1 / (2 * (CP * CP))) := lt_min hcL (by positivity)
    linarith
  have hmax : 0 < max C₀ CL := lt_of_lt_of_le hC₀ (le_max_left _ _)
  intro f
  obtain ⟨o1, o2⟩ := initial_comparison hm s r t htpos hD hne hp hker _ _ _ hbpos hmin hmax hW f
  exact ⟨o1, o2⟩

end AndersonAC.AgentS78

namespace Anderson.Sweep
open AndersonAC AndersonAC.S45 OAI.Anderson

theorem entry_of_initial {d m n₀ j : ℕ} {u cP CP cL CL C₀ C : ℝ}
    {B : CMat (Torus d m)} {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}
    (hs : S78.IsDampedEndpoint s r (S78.stageScale u j m))
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active)
    (hb : InitialBounds d m n₀ j u cP CP cL CL C₀ s r)
    (hC : CP ≤ C) (hc : 1/C ≤ cP) :
    EntryWithRows B s.active (fun i => r i.val) (S78.stageScale u j m) C := by
  obtain ⟨hdiag,hrow,hk,_,_,hm,_⟩ := hb
  refine ⟨⟨?_,?_,(activeState_norm hs hM).le.trans hk⟩,?_,hm⟩
  · intro i
    have hi := hdiag i.val i.property
    exact ⟨hi.2.2.2.trans hC,hc.trans hi.2.1⟩
  · intro i
    rw [activeState_eq hs hM]
    exact (hdiag i.val i.property).1
  · intro i
    exact (activeState_row hs hM i).trans (hrow i.val)

variable {d m n₀ j : ℕ} {u cP CP cL CL C₀ C K H : ℝ}
variable {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem active_comparable_initial {B : CMat (Torus d m)}
    (hm : 0 < m) (hu : u ∈ Set.Ioc (1/4:ℝ) 1)
    (hcP : 0 < cP) (hcL : 0 < cL) (hCL : 0 ≤ CL) (hC₀ : 0 < C₀)
    (hK : max C₀ CL ≤ K) (hK' : (min cL (1 / (2 * (CP * CP))) / 2)⁻¹ ≤ K)
    (hs : S78.IsDampedEndpoint s r (S78.stageScale u j m))
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active)
    (hb : InitialBounds d m n₀ j u cP CP cL CL C₀ s r) :
    let t := S78.stageScale u j m
    let b := S78.stageScale u n₀ m * t
    let old := activeState B s.active (fun i => r i.val) t
    formComparable (qform (old.D t))
      (spatialEnergy (fun x : s.active => x.val) b (S78.gradientEnergy (S78.nnGraph d m))) K := by
  have hne : s.active.Nonempty := by
    have hp := Fintype.card_pos (α := Torus d m)
    have hsize := hb.2.2.2.2.1
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le hsize))
  have hc := AgentS78.initial_comparison_of_deletion hm hu s r hs hne hcP hcL hCL hC₀ hb
  intro t b old f
  let e := Equiv.refl ↥s.active
  have ht : 0 < t := AgentS78.stageScale_pos' hu _ _
  have hb' : 0 < b := mul_pos (AgentS78.stageScale_pos' hu _ _) ht
  obtain ⟨hsymm,hward⟩ := AgentS78.ward_of_damped s r t ht.le hs e
  have hcf := hc (AgentS78.extendFun e f)
  rw [active_spatial,AgentS78.endpointEnergy_eq_S45 s r t e hsymm hward,
    AgentS78.extendFun_comp] at hcf
  have he : (fun x : s.active => AgentS78.extendFun e f x.val) = f :=
    AgentS78.extendFun_comp e f
  rw [he] at hcf
  have hw : 0 ≤ spatialEnergy (fun x : s.active => x.val) b
      (S78.gradientEnergy (S78.nnGraph d m)) f := by
    apply le_csInf
    · exact ⟨_,f,0,by simp,rfl⟩
    rintro a ⟨α,v,_,rfl⟩
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (div_nonneg (active_gradient_nonneg _ _) hb'.le)
  unfold old
  rw [activeState_of_stage hs hM]
  obtain ⟨hl,hh⟩ := hcf
  rw [← div_eq_inv_mul] at hl
  exact ⟨(div_le_div_of_nonneg_left hw (lt_max_of_lt_left hC₀) hK).trans hl,
    hh.trans (mul_le_mul_of_nonneg_right hK' hw)⟩

theorem split_comparable_initial {B B₀ : CMat (Torus d m)} {ξ : Torus d m → ℝ} {θ : ℝ}
    (hm : 0 < m) (hu : u ∈ Set.Ioc (1/4:ℝ) 1)
    (hcP : 0 < cP) (hcL : 0 < cL) (hCL : 0 ≤ CL) (hC₀ : 0 < C₀)
    (hK : max C₀ CL ≤ K) (hK' : (min cL (1 / (2 * (CP * CP))) / 2)⁻¹ ≤ K)
    (hk : 1 ≤ K) (hH : 4*(K+C^2) ≤ H)
    (hs : S78.IsDampedEndpoint s r (S78.stageScale u j m))
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B₀ s.active)
    (hb : InitialBounds d m n₀ j u cP CP cL CL C₀ s r)
    (hbefore : B₀ = before B s.active ξ θ) (hC : CP ≤ C) (hc : 1/C ≤ cP) :
    let t := S78.stageScale u j m
    let b := S78.stageScale u n₀ m * t
    let D := split B s.active (fun i => r i.val) ξ t θ
    D.Physical C → formComparable (qform (D.lifted.D t))
      (spatialEnergy (fun x : ↥s.active × Bool => x.1.val) b
        (S78.gradientEnergy (S78.nnGraph d m))) H := by
  intro t b D hD
  have he := (entry_of_initial hs hM hb hC hc).toEntry
  have h₀ : D.Start := he.start hbefore
  have hb' : 0 < b := mul_pos (AgentS78.stageScale_pos' hu _ _) hD.ht
  refine hD.lifted_comparable h₀ (fun x => x.val) hb' (active_gradient_nonneg _) hk hH ?_
  unfold D
  rw [split_start_state hbefore]
  exact active_comparable_initial hm hu hcP hcL hCL hC₀ hK hK' hs hM hb

end Anderson.Sweep
