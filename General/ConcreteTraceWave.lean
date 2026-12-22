module

public import General.ConcreteTracePreparation
public import General.ConcreteTraceAssembly
public import General.ConcreteComparisonSubstitute
public import General.ConcreteContinuationInstall

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Advancing one stage. The ambient reference is frozen on inactive
sites, so the damping condition needed by each clearing assembly is
retained there without any new estimates. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep AndersonAC S78 AgentS78

structure Boundary {d m : ℕ} (p : Potential (Torus d m)) (E cP CP t : ℝ)
    (s : Endpoint (Torus d m)) (r : Torus d m → ℂ) : Prop where
  position : Positioned p E t s r
  fixed : ∀ i ∈ s.active, s.g i i = r i
  rows : ∀ i, rowFour (normalizedInverse s t) i ≤ t ^ (1 + S78.delta)
  kernel : constantKernel s.active (endpointEnergy s r t)
  count : Fintype.card (Torus d m) ≤ 2 * s.active.card
  metric : SplitSweep.MetricBound s.active t
  inactive : ∀ i ∉ s.active, cP ≤ (r i).im ∧ ‖r i‖ ≤ CP

set_option maxHeartbeats 1000000 in
theorem advance (d : ℕ) (hd : 3 ≤ d) {C c P : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c) (hP : 0 ≤ P) :
    ∃ L ≥ (1:ℝ), ∃ t₀ > 0, ∀ {m : ℕ} {E cP CP t t' : ℝ}
      {p : Potential (Torus d m)} {old : Endpoint (Torus d m)} {r : Torus d m → ℂ},
    t' ≤ t → t < t₀ → (∀ i, cP ≤ (r i).im ∧ ‖r i‖ ≤ CP) →
    Rise p E C c P t t' old r →
    ∃ s z, Boundary p E cP CP t' s z ∧ Nonempty (StageStep d m L t t' old s r z) := by
  obtain ⟨B,hB,hr⟩ := repaired_wave d hd hC hc hP
  let L := max B 2
  have hL : B ≤ L := le_max_left _ _
  have hL₁ := hB.trans hL
  obtain ⟨u,hu,h⟩ := hr L hL
  refine ⟨L,hL₁,u,hu,?_⟩
  intro m E cP CP t t' p old r hle ht hb hstep
  obtain ⟨k,b,A,I,h₁,h₂,h₃,hs,hpos⟩ := hstep
  let a := Fin.last k
  obtain ⟨hcommit,s,r',hs'⟩ := h I h₁ h₂ h₃ (hle.trans_lt ht) hs.norm a
  let z := fun i => if i ∈ s.active then r' i else r i
  have hz (i) (hi : i ∈ s.active) : z i = r' i := if_pos hi
  have he := endpoint_congr hz t'
  have ht' := I.positive.1
  have ht₁ := ht'.trans_le hle
  have hpos' : Positioned p E t' s z := by
    refine ⟨hs'.active.trans hpos.active,?_,damped_congr hz hs'.damped⟩
    rw [hs'.matrix,hs'.active]
    exact hpos.matrix
  refine ⟨s,z,⟨hpos',fun i hi => (hs'.fixed i hi).trans (hz i hi).symm,hs'.rows,?_,?_,?_,?_⟩,
    ⟨⟨I.state 0,I.state a,hs.active,hs.affine_of_le ht₁ ht' hle (le_max_right _ _),
      hs.kernel_of_le ht₁ hL₁,assembly_nested I a,hcommit.kernel,hcommit.inverse,
      hs'.active,?_,hs'.new_K,?_⟩⟩⟩
  · rw [he]; exact hs'.kernel
  · rw [hs'.active]; exact I.activeCount a
  · rw [hs'.active]; exact I.metric a
  · intro i hi
    simp only [z,if_neg hi]
    exact hb i
  · refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg ht'.le _)).mpr fun i => ?_
    by_cases hi : i ∈ s.active
    · rw [Pi.sub_apply,hz i hi]
      exact (norm_le_pi_norm (r'-r) i).trans hs'.r_close
    · simp only [Pi.sub_apply,z,if_neg hi,sub_self,norm_zero]
      exact Real.rpow_nonneg ht'.le _
  · intro y hy
    unfold Xof
    rw [he]
    exact hs'.new_inv y hy

end Anderson.Scheduling.Recenter
