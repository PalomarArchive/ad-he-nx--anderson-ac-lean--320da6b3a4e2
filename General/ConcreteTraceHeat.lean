module

public import General.ConcreteTraceGate
public import General.ConcreteTraceAssembly

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The strict lag slack and the fourth-row bound needed before each
adaptive heat trial follow simultaneously from the already committed
prefix. No conditions on the proposed next trial are used. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open AndersonAC S78 Sweep Filter
open scoped Topology

def heatLag (t : ℝ) : ℝ := t ^ (0.01 * S78.delta)

theorem heatLag_tendsto : Tendsto heatLag (𝓝[>] 0) (𝓝 0) := by
  have he : 0 < 0.01 * S78.delta := by norm_num [S78.delta]
  have h : Tendsto heatLag (𝓝 0) (𝓝 0) := by
    unfold heatLag
    simpa only [Real.zero_rpow he.ne'] using
      (Real.continuous_rpow_const he.le).tendsto 0
  exact h.mono_left nhdsWithin_le_nhds

structure HeatReady {d m : ℕ} (t : ℝ) (s : Endpoint (Torus d m)) (r : Torus d m → ℂ) : Prop where
  rows : ∀ i, rowFour (normalizedInverse s t) i ≤ (4/5) * S6.fourthCap t
  lag : ∀ i ∈ s.active, ‖s.g i i - r i‖ ≤ heatLag t * t ^ S6.betaW

theorem assembly_ready (d : ℕ) (hd : 3 ≤ d) {C c P : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c) (hP : 0 ≤ P) :
    ∃ t₀ > 0, ∀ {m k : ℕ} {t b : ℝ} {r : Torus d m → ℂ}
      (I : AssemblyInput d m k t b r), I.C = C → I.c = c → I.P = P → t < t₀ →
    ∀ a, HeatReady t (I.state a) r := by
  obtain ⟨D,v,hD,hv,hbound⟩ := SolS78.committed_assembly_of_estimates
    SolS78.finiteFormInput_proof SolS78.assemblyMatrixBounds_proof SolS78.assemblyEnergyBounds_proof
    d hd C c P hC hc hP
  let e := 0.42 * S78.delta - (d:ℝ)*S78.nu d
  let f := 0.01 * S78.delta + S6.betaW
  have hef : f < e := by
    unfold f e
    rw [(SolS78.assembly_exponent_margins_proof d hd).1]
    norm_num [S6.betaW,S6.delta,S78.delta]
  obtain ⟨z,hz,habs⟩ := SolS78.reset_radius_small (e-f) (1/D) (sub_pos.mpr hef) (by positivity)
  refine ⟨min v z,lt_min hv hz,?_⟩
  intro m k t b r I he he' he'' ht a
  obtain ⟨hu,hw⟩ := lt_min_iff.mp ht
  obtain ⟨_,hlag,hr,_⟩ := hbound m k t b r I he he' he'' hu a
  have ht0 := I.positive.1
  refine ⟨fun i => ?_,fun i hi => ?_⟩
  · have hh := (hr i).2.le
    norm_num [S6.fourthCap,S6.delta,S78.delta] at hh ⊢
    exact hh
  · have hh := (le_div_iff₀' hD).mp (habs t ht0 hw)
    refine (hlag i hi).trans ?_
    rw [heatLag,← Real.rpow_add ht0]
    change D * t ^ e ≤ t ^ f
    calc D * t ^ e = D * t ^ (e-f) * t ^ f := by
            rw [mul_assoc, ← Real.rpow_add ht0, sub_add_cancel]
         _ ≤ t ^ f := mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) hh

theorem HeatReady.restrict {d m : ℕ} {t : ℝ} {s : Endpoint (Torus d m)} {r : Torus d m → ℂ}
    (h : HeatReady t s r) (U : Sites d m) (hU : U ⊆ s.active) :
    (∀ i, S6.fourthRow (S6.scaledInverse t (S45.restrict s.g U)) i ≤ (4/5)*S6.fourthCap t) ∧
    (∀ i : U, ‖s.g i.val i.val - r i.val‖ ≤ heatLag t * t ^ S6.betaW) := by
  refine ⟨fun i => ?_,fun i => h.lag i.val (hU i.property)⟩
  let f := fun j => ‖normalizedInverse s t i.val j‖ ^ 4
  change (∑ j : U, f j.val) ≤ _
  rw [Finset.sum_coe_sort U f]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    (fun _ _ _ => pow_nonneg (norm_nonneg _) _)).trans (h.rows i.val)

theorem linked_of_ready (d : ℕ) (hd : 3 ≤ d) {C c P : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c) (hP : 0 ≤ P) :
    ∃ t₀ > 0, ∀ {m k : ℕ} {t b : ℝ} {r : Torus d m → ℂ}
      (s : Fin (k+1) → Endpoint (Torus d m)) (link : Fin k → Prop),
    t < t₀ →
    (∀ n : Fin (k+1), (∀ a : Fin k, a.castSucc < n → link a) →
      ∃ I : AssemblyInput d m n.val t b r,
        I.C = C ∧ I.c = c ∧ I.P = P ∧ I.state 0 = s 0 ∧ I.state (Fin.last n.val) = s n) →
    (∀ a : Fin k, HeatReady t (s a.castSucc) r → link a) → ∀ a, link a := by
  obtain ⟨t₀,ht₀,hready⟩ := assembly_ready d hd hC hc hP
  refine ⟨t₀,ht₀,?_⟩
  intro m k t b r s link ht hassemble hnext a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨I,h₁,h₂,h₃,_,he⟩ := hassemble a.castSucc (fun i hi => ih i hi)
    apply hnext
    rw [← he]
    exact hready I h₁ h₂ h₃ ht _

end Anderson.Scheduling.Schedule.Replay
