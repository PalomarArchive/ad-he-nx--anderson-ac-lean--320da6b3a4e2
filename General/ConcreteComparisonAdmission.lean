module

public import General.ConcreteComparisonClosing
public import General.ConcreteContinuationAssembly
public import General.ConcreteTraceStage
public import General.ConcreteDecayAdmission

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial data of a clearing wave, uniformly in its stage and volume.
The constants can be selected before the trial and geometry budgets. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC S78 Scales Sweep Split

structure Ingress (d : ℕ) (cP CP cL CL C₀ C M c u : ℝ) : Prop where
  lower : 0 < c
  mass : c ≤ cP
  rate : c ≤ SolS6.localizationRate d cP / 4
  bottom : c ≤ (2 * max (C₀ + C^2) CL)⁻¹
  upper : 1 ≤ M
  size : CP ≤ M
  balance : 4/(3*cP) ≤ M
  top : (min (1/(4*C^2)) cL / 2)⁻¹ ≤ M
  lag : 20 * (2*C)^3 * (4:ℝ)^S45.beta ≤ M
  positive : 0 < u
  scale : u ≤ (cP/4)^2
  small : ∀ t : ℝ, 0 < t → t < u → 2 * t ^ (0.10 * S78.delta) ≤ 1/2

variable {d j m : ℕ} {cP CP cL CL C₀ C M c u g : ℝ}

theorem ingress (d : ℕ) (hcP : 0 < cP) (hC₀ : 0 < C₀) (CP cL CL C : ℝ) :
    ∃ M₀ ≥ 1, ∃ c u : ℝ, ∀ M ≥ M₀, Ingress d cP CP cL CL C₀ C M c u := by
  obtain ⟨v,hv,hv'⟩ := AgentS45.power_small (e := 0.10 * S78.delta)
    (a := 1/4) (by norm_num [S78.delta]) (by norm_num)
  let c := min cP (min (SolS6.localizationRate d cP / 4) (2 * max (C₀ + C^2) CL)⁻¹)
  have hc : 0 < c := by
    have hr := (SolS6.localization_rate_bound d cP hcP).1
    have hm : 0 < max (C₀+C^2) CL := lt_max_of_lt_left (by positivity)
    exact lt_min hcP (lt_min (by positivity) (by positivity))
  let u := min v ((cP/4)^2)
  let M₀ := max 1 (max CP (max (4/(3*cP)) (max ((min (1/(4*C^2)) cL / 2)⁻¹)
    (20 * (2*C)^3 * (4:ℝ)^S45.beta))))
  refine ⟨M₀,le_max_left _ _,c,u,?_⟩
  intro M hM
  simp only [M₀,max_le_iff] at hM
  have hc' : c ≤ _ := min_le_right _ _
  refine ⟨hc,min_le_left _ _,(le_min_iff.mp hc').1,(le_min_iff.mp hc').2,
    hM.1,hM.2.1,hM.2.2.1,hM.2.2.2.1,hM.2.2.2.2,lt_min hv (by positivity),min_le_right _ _,?_⟩
  intro t ht htt
  have hv'' := hv' t ht (htt.trans_le (min_le_left _ _))
  rw [AgentS45.power_rpow] at hv''
  linarith

private theorem positive_spatial (A : Finset (Torus d m)) {b : ℝ} (hb : 0 < b)
    (f : Torus d m → ℝ) : 0 ≤ spatialEnergy (nnGraph d m) A b f := by
  rw [active_spatial]
  apply le_csInf
  · exact ⟨_,(fun x => f x.val),0,by simp,rfl⟩
  rintro a ⟨α,v,_,rfl⟩
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (div_nonneg (active_gradient_nonneg _ _) hb.le)

theorem Ingress.comparison (h : Ingress d cP CP cL CL C₀ C M c u)
    (hg : 0 < g) (hs : g ≤ 1) (hm : 0 < m) (hj : startDepth g ≤ j) (hj' : j ≤ m)
    (ht : initial g m < u) (hC : 1 ≤ C) (hCP : CP ≤ C) (hcp : 1/C ≤ cP)
    (hcL : 0 < cL) (hCL : 0 < CL) (hC₀ : 0 < C₀)
    {old sw : Endpoint (Torus d m)} {r : Torus d m → ℂ}
    (hb : InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ old r)
    (hi : Installed C (level g j m) (level g (j+1) m) old sw r) :
    ∀ f, c * spatialEnergy (nnGraph d m) sw.active (initial g m * level g (j+1) m) f ≤
      endpointEnergy sw r (level g (j+1) m) f ∧
      endpointEnergy sw r (level g (j+1) m) f ≤
      M * spatialEnergy (nnGraph d m) sw.active (initial g m * level g (j+1) m) f := by
  have he : level g j m = stageScale (factor g) j m := level_formula hj m
  have he' := fraction_scale hg hj m
  have hε := h.small _ (level_pos hg j m) ((level_le_start hg hj m).trans_lt ht)
  rw [he] at hi he' hε
  obtain ⟨hl,hu⟩ := fraction_bounds hg hj hj'
  have ha := hi.assembly_comparison hm (factor_range hg hs) hC hCP hcp hcL hCL.le hC₀ hb
    (θ := fraction g j m) (by linarith) (by linarith) he' hε
  have h₀ : stageScale (factor g) (startDepth g) m = initial g m := start_scale g m
  rw [h₀] at ha
  have ht₀ := (level_pos hg (startDepth g) m).trans_eq (level_start g m)
  intro f
  have hw := positive_spatial sw.active (mul_pos ht₀ (level_pos hg (j+1) m)) f
  exact ⟨(mul_le_mul_of_nonneg_right h.bottom hw).trans (ha f).1,
    (ha f).2.trans (mul_le_mul_of_nonneg_right h.top hw)⟩

theorem Ingress.admit (h : Ingress d cP CP cL CL C₀ C M c u)
    (hg : 0 < g) (hs : g ≤ 1) (hm : 0 < m) (hj : startDepth g ≤ j) (hj' : j ≤ m)
    (ht : initial g m < u) (hC : 1 ≤ C) (hCP : CP ≤ C) (hcp : 1/C ≤ cP)
    (hcL : 0 < cL) (hCL : 0 < CL) (hC₀ : 0 < C₀)
    {old sw : Endpoint (Torus d m)} {r : Torus d m → ℂ}
    (hb : InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ old r)
    (hi : Installed C (level g j m) (level g (j+1) m) old sw r) :
    Admission sw r (level g (j+1) m) (initial g m * level g (j+1) m) M c := by
  refine ⟨h.comparison hg hs hm hj hj' ht hC hCP hcp hcL hCL hC₀ hb hi,hi.rows,?_⟩
  intro i hi'
  exact (hi.lag i hi').trans (mul_le_mul_of_nonneg_right h.lag
    (Real.rpow_nonneg (level_pos hg _ _).le _))

end Anderson.Scheduling.Schedule.Replay.Metric
