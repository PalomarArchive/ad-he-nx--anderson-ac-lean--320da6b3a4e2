module

public import General.ConcreteContinuationInstalled

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Quantitative post-sweep bounds at the ambient scale. In particular
the row cap and the incoming lag bound for the clearing wave hold
simultaneously with both affine energy inequalities. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45 OAI.Anderson AgentS78
open scoped Matrix.Norms.L2Operator

variable {d m : ℕ} {old sw : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}
  {t t' A C : ℝ}

theorem Installed.affine_of_le (h : Installed C t t' old sw r)
    (ht : 0 < t) (ht' : 0 < t') (hle : t' ≤ t) (hA : 2 ≤ A)
    (y : Torus d m → ℝ) (hy : S78.neutral old.active y) :
    (1-A*t^(0.10*S78.delta)) * stageTarget old r t t' old.active y ≤ Xof sw r t' y ∧
    Xof sw r t' y ≤ (1+A*t^(0.10*S78.delta)) * stageTarget old r t t' old.active y := by
  have htgt : 0 ≤ stageTarget old r t t' old.active y :=
    add_nonneg (mul_nonneg (by positivity) (Xof_nonneg _ _ _ _))
      (mul_nonneg (sub_nonneg.mpr ((div_le_one ht).mpr hle))
        (Finset.sum_nonneg fun _ _ => by positivity))
  have hs := mul_le_mul_of_nonneg_right hA
    (Real.rpow_nonneg ht.le (0.10*S78.delta))
  obtain ⟨hl,hu⟩ := h.affine y hy
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hs _) htgt) hl,
    hu.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hs) htgt)⟩

theorem Installed.kernel_of_le (h : Installed C t t' old sw r)
    (ht : 0 < t) (hA : 1 ≤ A) :
    Kn sw t' ≤ Kn old t + A*t^(0.10*S78.delta) :=
  h.kernel.trans (add_le_add le_rfl (le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) hA))

theorem install_lag {θ : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (hθ : 1/4 ≤ θ) (he : θ*t = t') :
    20 * (2*C)^3 * power t beta ≤ (20 * (2*C)^3 * (4:ℝ)^S45.beta) *
      t' ^ (0.42 * S78.delta) := by
  have hh : t ≤ 4*t' := by nlinarith
  have hp : 0 < t' := by linarith
  rw [show 0.42*S78.delta = beta by norm_num [S78.delta,beta,S45.delta],mul_assoc (20 * (2*C)^3) _ _,
    ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hh
    (by norm_num [beta,S45.delta])) (by positivity)

set_option maxHeartbeats 2000000 in
theorem installed_of_records {C R : ℝ} (hC : 1 ≤ C) (hR : 0 < R) :
    ∃ t₀ > 0, ∀ {d m : ℕ} {B B₀ : CMat (Torus d m)} {t t' θ : ℝ}
      (old : S78.Endpoint (Torus d m)) (r : Torus d m → ℂ) (ξ : Torus d m → ℝ),
    0 < t → t < t₀ → 1/4 ≤ θ → θ ≤ 5/8 → θ*t = t' →
    S78.IsDampedEndpoint old r t → old.active.Nonempty →
    S78.constantKernel old.active (S78.endpointEnergy old r t) →
    S45.restrict old.M old.active = SolS78.activeSchur B₀ old.active →
    B.IsSymm → B.IsHermitian → B₀ = before B old.active ξ θ →
    let r₀ := fun i : old.active => r i.val
    let D := split B old.active r₀ ξ t θ
    Entry B₀ old.active r₀ t C →
    (∀ i, (activeState B₀ old.active r₀ t).fourthRow t Finset.univ i ≤ rowCap t) →
    ∀ (σ : ℕ → Option ↥old.active) (N : ℕ), FreshOrder σ N → kept σ N = ∅ →
    (∀ k ≤ N, D.Budget σ k) → D.ReserveBudget σ N R → D.FormBudget σ N →
    Installed C t t' old (packed B old.active r t') r := by
  obtain ⟨u,hu,hdiag⟩ := SplitSweep.final_estimate hC
  obtain ⟨v,hv,hkernel⟩ := SplitSweep.outgoing_kernel hC
  obtain ⟨w,hw,hrow⟩ := AgentS45.endpoint_margin_proof R hR
  obtain ⟨a,ha,hcomp⟩ := SplitSweep.completed hC
  obtain ⟨b,hb,hpow⟩ := AgentS45.power_small (show 0 < S45.delta/10 by norm_num [S45.delta])
    (show (0:ℝ) < 1/12 by norm_num)
  refine ⟨min (min u v) (min w (min a b)),lt_min (lt_min hu hv) (lt_min hw (lt_min ha hb)),?_⟩
  intro d m B B₀ t t' θ old r ξ ht hsmall hl hu hθ ho hn hker hM hs hh hbefore r₀ D he hr
    σ N hf hd hbu hres hL
  let _ : Nonempty old.active := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  simp only [lt_min_iff] at hsmall
  have h : D.Physical C := he.physical ht ⟨hl,hu.trans (by norm_num)⟩ hC hs hh _
  have h₀ : D.Start := he.start hbefore
  have hpass : D.Successful := ⟨σ,N,hf,hd,hbu⟩
  have ht' : 0 < t' := hθ ▸ mul_pos (by linarith : 0 < θ) ht
  have hp : 0 < 1/C := by positivity
  have hbroad (i) (hi : i ∈ old.active) : 1/C ≤ (r i).im := (he.broad ⟨i,hi⟩).2
  have hpos (i) (hi : i ∈ old.active) := hp.le.trans (hbroad i hi)
  let sw := packed B old.active r t'
  have hsw : S78.IsDampedEndpoint sw r t' := packed_damped ht' hp hs hh hbroad
  have hM' : S45.restrict sw.M sw.active = SolS78.activeSchur B sw.active := final_block _ _
  have hbase : D.base Finset.univ = activeState B₀ old.active r₀ t := split_start_state hbefore
  have heq : D.outgoing = activeState B old.active r₀ t' := by
    unfold D SplitSweep.outgoing
    rw [split_exit_matrix hθ]
    rfl
  have hstart : constantKernel ((D.base Finset.univ).D D.t) := by
    rw [hbase,activeState_of_stage ho hM]
    exact (endpoint_kernel ht.le ho hpos).mp hker
  obtain ⟨_,haff,hfin⟩ := hcomp _ D h hsmall.2.2.1 h₀ hstart σ N hf hd hbu hL
  have he' : D.θ * D.t = t' := hθ
  have hk := hkernel _ D h hsmall.1.2 h₀ hpass
  erw [he',heq,hbase,show D.t = t from rfl,activeState_norm ho hM,activeState_norm hsw hM',power_tenth] at hk
  refine ⟨rfl,hsw,ambient_affine ht ht' hθ ho hM hsw hbefore haff,hk,?_,?_,?_,?_⟩
  · have hk' : Kn old t ≤ 1/3 := by
      unfold Kn
      rw [← activeState_norm ho hM]
      exact he.contraction
    have hh := hpow t ht hsmall.2.2.2
    rw [power_tenth] at hh
    exact hk.trans ((add_le_add hk' hh.le).trans (by norm_num))
  · apply (endpoint_kernel ht'.le hsw hpos).mpr
    rw [← activeState_of_stage hsw hM']
    rw [he',heq] at hfin
    exact hfin
  · intro i
    by_cases hi : i ∈ sw.active
    · have htr := hrow D.t D.θ h.ht hsmall.2.1 h.range.1 hu
      have hfr := h.outgoing_rows h₀ hf hd (split_rows hbefore hr) hres
      have hm := ((hfr ⟨i,hi⟩).trans_lt htr.1).le
      change D.outgoing.fourthRow (D.θ * D.t) Finset.univ ⟨i,hi⟩ ≤
        (7/10) * rowCap (D.θ * D.t) at hm
      rw [he',heq] at hm
      rw [← row_exact hsw hM' ⟨i,hi⟩,show (0.7:ℝ) = 7/10 by norm_num]
      exact hm
    · have hz : S78.rowFour (S78.normalizedInverse sw t') i = 0 := by
        simp [S78.rowFour,S78.normalizedInverse,hsw.2.1 i _ (Or.inl hi)]
      rw [hz]
      positivity
  · intro i hi
    have hdi := (hdiag _ D h hsmall.1.1 h₀ hpass ⟨i,hi⟩).1
    change ‖D.outgoing.g ⟨i,hi⟩ ⟨i,hi⟩ - r i‖ ≤ _ at hdi
    erw [heq,activeState_eq hsw hM'] at hdi
    exact hdi.trans (install_lag hC ht hl hθ)

end Anderson.Sweep
