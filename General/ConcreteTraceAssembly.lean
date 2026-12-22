module

public import General.ConcreteTraceAssemblyRows
public import General.ConcreteComparisonRefresh
public import AndersonAC.AgentS78.StageFromSections
public import AndersonAC.S78Scale.Proofs
public import AndersonAC.S78.AssemblyEndpoints
public import AndersonAC.S78.CommittedAssembly

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Transfer from the actual committed clearing matrices to the next
reset. The assembly estimate is simultaneous over all committed
prefixes. Its constants do not depend on the number of components. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open AndersonAC AndersonAC.S78 AndersonAC.AgentS78

variable {d m k : ℕ} {t b : ℝ} {r : Torus d m → ℂ}

/-- The closing estimate for an arbitrary prefix of a clearing wave. -/
structure Committed (I : AssemblyInput d m k t b r) (a : Fin (k+1)) : Prop where
  kernel : Kn (I.state a) t ≤ Kn (I.state 0) t + t ^ (0.10 * S78.delta)
  inverse : ∀ y, neutral (I.state a).active y →
    (1 + t ^ (0.10 * S78.delta))⁻¹ * Xof (I.state 0) r t y ≤ Xof (I.state a) r t y ∧
    Xof (I.state a) r t y ≤ (1 - t ^ (0.10 * S78.delta))⁻¹ * Xof (I.state 0) r t y

theorem frozen_wave (d : ℕ) (hd : 3 ≤ d) {C c P : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c) (hP : 0 ≤ P) :
    ∃ A ≥ (1:ℝ), ∃ t₀ > 0, ∀ {m k : ℕ} {t b : ℝ} {r : Torus d m → ℂ}
      (I : AssemblyInput d m k t b r),
    I.C = C → I.c = c → I.P = P → t < t₀ → Kn (I.state 0) t ≤ 5/12 →
    ∀ a, Committed I a ∧ Frozen A t (I.state a) r := by
  obtain ⟨B,hB,u,hu,hrows⟩ := assembly_rows d hC hc
  obtain ⟨D,v,hD,hv,hbound⟩ := SolS78.committed_assembly_of_estimates
    SolS78.finiteFormInput_proof SolS78.assemblyMatrixBounds_proof SolS78.assemblyEnergyBounds_proof
    d hd C c P hC hc hP
  obtain ⟨w,hw,hkn⟩ := SolS78.reset_radius_small (0.10*S78.delta) (1/16)
    (by norm_num [S78.delta]) (by norm_num)
  let e := 0.42 * S78.delta - (d:ℝ)*S78.nu d
  let f := 0.36 * S78.delta
  have hef : f < e := (SolS78.assembly_exponent_margins_proof d hd).2.1
  obtain ⟨z,hz,habs⟩ := SolS78.reset_radius_small (e-f) (1/D) (sub_pos.mpr hef) (by positivity)
  let A := max (max B C) (1/c)
  have hA : C ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have ha : 1 ≤ A := hC.trans hA
  have h₁ : 1 / A ≤ c := by
    rw [div_le_iff₀ (by linarith : 0 < A)]
    exact (div_le_iff₀' hc).mp (le_max_right _ _)
  refine ⟨A,ha,min (min u v) (min w z),lt_min (lt_min hu hv) (lt_min hw hz),?_⟩
  intro m k t b r I he he' he'' ht hk a
  obtain ⟨ht0,ht1,_⟩ := I.positive
  simp only [lt_min_iff] at ht
  obtain ⟨hK,hlag,hr,hker,_,hinv⟩ := hbound m k t b r I he he' he'' ht.1.2 a
  have hcommit : Committed I a := ⟨hK,hinv⟩
  have hnorm : Kn (I.state a) t < 1 / 2 :=
    hcommit.kernel.trans_lt (by linarith [hkn t ht0 ht.2.1])
  have hlag' (i) (hi : i ∈ (I.state a).active) : ‖(I.state a).g i i - r i‖ ≤ t ^ f := by
    have hh := (le_div_iff₀' hD).mp (habs t ht0 ht.2.2)
    refine (hlag i hi).trans ?_
    change D * t ^ e ≤ t ^ f
    calc D * t ^ e = D * t ^ (e-f) * t ^ f := by
            rw [mul_assoc, ← Real.rpow_add ht0, sub_add_cancel]
         _ ≤ t ^ f := mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) hh
  refine ⟨hcommit,I.physical a,?_,?_,hlag',hnorm,fun i _ => (hr i).2,?_,hker⟩
  · have hs := I.activeCount a
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hs))
  · intro i _
    have hi := I.damping i
    rw [he,he'] at hi
    exact ⟨hi.2.2.trans hA,h₁.trans hi.1⟩
  · refine (hrows I a he he' ht.1.1 hnorm hlag').trans ?_
    have hb : B ≤ A := (le_max_left _ _).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (by linarith)
      (zero_le_one.trans (LogLoss.at_small ht0 ht1).1)

theorem repaired_wave (d : ℕ) (hd : 3 ≤ d) {C c P : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c) (hP : 0 ≤ P) :
    ∃ B ≥ (1:ℝ), ∀ L ≥ B, ∃ t₀ > 0, ∀ {m k : ℕ} {t b : ℝ} {r : Torus d m → ℂ}
      (I : AssemblyInput d m k t b r),
    I.C = C → I.c = c → I.P = P → t < t₀ → Kn (I.state 0) t ≤ 5/12 →
    ∀ a, Committed I a ∧ ∃ s' r', Repaired L t (I.state a) r s' r' := by
  obtain ⟨A,hA,t,ht,hfr⟩ := frozen_wave d hd hC hc hP
  obtain ⟨B,hB,hreset⟩ := refresh hA
  refine ⟨B,hB,?_⟩
  intro L hL
  obtain ⟨u,hu,hr⟩ := hreset L hL
  refine ⟨min t u,lt_min ht hu,?_⟩
  intro m k t' b r I he he' he'' hs hk a
  obtain ⟨ht',hu'⟩ := lt_min_iff.mp hs
  obtain ⟨hcm,hfr'⟩ := hfr I he he' he'' ht' hk a
  exact ⟨hcm,hr t' I.positive.1 hu' _ _ hfr'⟩

end Anderson.Scheduling.Recenter
