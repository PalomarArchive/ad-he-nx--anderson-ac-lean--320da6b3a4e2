module

public import General.ConcreteTraceComparison
public import General.ConcreteTracePhysical
public import AndersonAC.AgentS78.Comparators

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The two-port comparison at an actual stage is a consequence of the
damped matrix, the active Schur identity and the incoming stage bounds. -/
noncomputable section
namespace Anderson.Sweep
open AndersonAC AndersonAC.S45 OAI.Anderson

variable {I : Type} [Fintype I] [DecidableEq I]

theorem active_spatial (G : SimpleGraph I) (A : Finset I) (b : ℝ) (f : I → ℝ) :
    S78.spatialEnergy G A b f =
      spatialEnergy (fun x : A => x.val) b (S78.gradientEnergy G) (fun x => f x.val) := by
  unfold S78.spatialEnergy spatialEnergy
  congr 1
  ext a
  constructor
  · rintro ⟨α,v,he,rfl⟩
    refine ⟨fun x => α x.val,v,fun x => he _ x.property,?_⟩
    simp only [l2sq,Real.norm_eq_abs,sq_abs,div_eq_inv_mul]
    rw [Finset.sum_coe_sort A (fun x => α x ^ 2)]
  · rintro ⟨α,v,he,rfl⟩
    let u := AgentS78.extendFun (Equiv.refl ↥A) α
    have hu : (fun i : A => u i.val) = α := AgentS78.extendFun_comp (Equiv.refl ↥A) α
    refine ⟨u,v,?_,?_⟩
    · intro i hi
      have h := he ⟨i,hi⟩
      rw [← hu] at h
      exact h
    · rw [← Finset.sum_coe_sort A (fun x => u x ^ 2),← hu]
      simp only [l2sq,Real.norm_eq_abs,sq_abs,div_eq_inv_mul]

omit [DecidableEq I] in
theorem active_gradient_nonneg (G : SimpleGraph I) (v : I → ℝ) :
    0 ≤ S78.gradientEnergy G v := by
  classical
  unfold S78.gradientEnergy
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs <;> positivity

theorem activeState_of_stage {B : CMat I} {s : S78.Endpoint I} {r : I → ℂ} {t : ℝ}
    (hs : S78.IsDampedEndpoint s r t)
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active) :
    activeState B s.active (fun i => r i.val) t = AgentS78.toS45 s r (Equiv.refl ↥s.active) := by
  change S45.State.mk (activeState B s.active (fun i => r i.val) t).g _ = _
  rw [activeState_eq hs hM]
  rfl

theorem split_start_state {B B₀ : CMat I} {A : Finset I} {r : A → ℂ} {ξ : I → ℝ} {t θ : ℝ}
    (h : B₀ = before B A ξ θ) :
    (split B A r ξ t θ).base Finset.univ = activeState B₀ A r t := by
  let D := split B A r ξ t θ
  have he : (D.base Finset.univ).g = (activeState B₀ A r t).g := split_start_matrix h
  have hr : (D.base Finset.univ).r = r := funext D.base_r
  change S45.State.mk (D.base Finset.univ).g (D.base Finset.univ).r = _
  rw [he,hr]
  rfl

variable {d m n₀ j : ℕ} {u cP CP cL CL C₀ C K H : ℝ}
variable {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem active_comparable {B : CMat (Torus d m)}
    (hm : 0 < m) (hu : u ∈ Set.Ioc (1/4:ℝ) 1)
    (hcP : 0 < cP) (hcL : 0 < cL) (hCL : 0 ≤ CL) (hC₀ : 0 < C₀)
    (hK : max C₀ CL ≤ K) (hK' : (min cL (1 / (2 * (CP * CP))) / 2)⁻¹ ≤ K)
    (hs : S78.IsDampedEndpoint s r (S78.stageScale u j m))
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B s.active)
    (hb : S78.StageBounds d m n₀ j u cP CP cL CL C₀ s r) :
    let t := S78.stageScale u j m
    let b := S78.stageScale u n₀ m * t
    let old := activeState B s.active (fun i => r i.val) t
    formComparable (qform (old.D t))
      (spatialEnergy (fun x : s.active => x.val) b (S78.gradientEnergy (S78.nnGraph d m))) K := by
  have hne : s.active.Nonempty := by
    have hp := Fintype.card_pos (α := Torus d m)
    have hsize := hb.2.2.2.2.1
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le hsize))
  have hc := AgentS78.initial_comparison_of_stageBounds hm hu s r hs hne hcP hcL hCL hC₀ hb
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

theorem split_comparable {B B₀ : CMat (Torus d m)} {ξ : Torus d m → ℝ} {θ : ℝ}
    (hm : 0 < m) (hu : u ∈ Set.Ioc (1/4:ℝ) 1)
    (hcP : 0 < cP) (hcL : 0 < cL) (hCL : 0 ≤ CL) (hC₀ : 0 < C₀)
    (hK : max C₀ CL ≤ K) (hK' : (min cL (1 / (2 * (CP * CP))) / 2)⁻¹ ≤ K)
    (hk : 1 ≤ K) (hH : 4*(K+C^2) ≤ H)
    (hs : S78.IsDampedEndpoint s r (S78.stageScale u j m))
    (hM : S45.restrict s.M s.active = SolS78.activeSchur B₀ s.active)
    (hb : S78.StageBounds d m n₀ j u cP CP cL CL C₀ s r)
    (hbefore : B₀ = before B s.active ξ θ) (hC : CP ≤ C) (hc : 1/C ≤ cP) :
    let t := S78.stageScale u j m
    let b := S78.stageScale u n₀ m * t
    let D := split B s.active (fun i => r i.val) ξ t θ
    D.Physical C → formComparable (qform (D.lifted.D t))
      (spatialEnergy (fun x : ↥s.active × Bool => x.1.val) b
        (S78.gradientEnergy (S78.nnGraph d m))) H := by
  intro t b D hD
  have he := (entryWithRows_of_stage hs hM hb hC hc).toEntry
  have h₀ : D.Start := he.start hbefore
  have hb' : 0 < b := mul_pos (AgentS78.stageScale_pos' hu _ _) hD.ht
  refine hD.lifted_comparable h₀ (fun x => x.val) hb' (active_gradient_nonneg _) hk hH ?_
  unfold D
  rw [split_start_state hbefore]
  exact active_comparable hm hu hcP hcL hCL hC₀ hK hK' hs hM hb

end Anderson.Sweep
