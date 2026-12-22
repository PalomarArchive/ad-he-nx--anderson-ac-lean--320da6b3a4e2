module

public import General.ConcreteComparisonSeedBounds
public import General.ConcreteComparisonInitial
public import General.ConcreteComparisonCharge

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial endpoint bounds after all accepted preliminary deletions
and the measurable diagonal reset. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep Split AndersonAC S78 AgentS78
open scoped Matrix.Norms.L2Operator

variable {d m : ℕ} {cP CP cL CL C₀ C₁ A B C g E p : ℝ} {D : Data (Torus d m)}
  {r : ℂ} {P : Law} {W : Split P (rarity d)} {ω : Sample d m}
  {L : Finset (Torus d m)} {s : Endpoint (Torus d m)} {z : Torus d m → ℂ}
  {T : ∀ i : Block d m g, PreScore i C}

theorem first_norm (h : Initial D cP CP cL CL C₀) (ho : D.SurvivorControl A L)
    (hr : Repaired B D.t (snapshot D L) D.r s z) (hl : Loss cP B D.t) :
    Kn s D.t ≤ 1 / 4 := by
  have hk := hr.new_K
  rw [snapshot_norm] at hk
  linarith [ho.2.1,h.margins.kernel,hl.deletion,hl.correction,hl.cap,
    show S45.power D.t (S45.delta / 10) = D.t ^ (0.10 * S78.delta) by
      unfold S45.power; norm_num [S45.delta,S78.delta]]

theorem first_broad (h : Initial D cP CP cL CL C₀) (hcP : 0 < cP) (hcp : cP ≤ CP)
    (hr : Repaired B D.t (snapshot D L) D.r s z) (hl : Loss cP B D.t)
    (i : Torus d m) (hi : i ∈ s.active) :
    s.g i i = z i ∧ cP/2 ≤ (z i).im ∧ (z i).im ≤ 2*CP ∧ ‖z i‖ ≤ 2*CP := by
  have hnorm : ‖z i - D.r i‖ ≤ D.t ^ (0.35 * S78.delta) :=
    (norm_le_pi_norm (z - D.r) i).trans hr.r_close
  have hdiff : |(z i).im - (D.r i).im| ≤ D.t ^ (0.35 * S78.delta) := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hnorm
  have hh : ‖z i‖ ≤ 2*CP := by
    refine (norm_le_norm_sub_add _ (D.r i)).trans ?_
    have hb := mul_le_mul_of_nonneg_right hl.cap hcP.le
    linarith [hl.movement,(h.broad i).2]
  exact ⟨hr.fixed i hi,(hl.scaled hcP (h.broad i).1 hdiff).1,(Complex.im_le_norm _).trans hh,hh⟩

theorem first_forms (h : Initial D cP CP cL CL C₀) (hcP : 0 < cP)
    (hCL : 0 < CL) (hC₁ : 2*C₀ ≤ C₁) (hB : 0 ≤ B)
    (ho : D.SurvivorControl A L) (hr : Repaired B D.t (snapshot D L) D.r s z)
    (hl : Loss cP B D.t) (y : Torus d m → ℝ) (hy : neutral s.active y) :
    let X := Xof s z D.t y
    let W := Data.lattice d m y
    cL/4 * (D.t * D.t) * W ≤ X ∧
    X ≤ C₁ * (∑ i ∈ s.active, (y i) ^ 2) + (2*CL) * (D.t * D.t) * W ∧
    X ≤ (1 + 1.1 * D.t ^ (0.005 * S78.delta)) * (∑ i ∈ s.active, (y i) ^ 2 / (z i).im ^ 2) +
      (2*CL) * D.t * W := by
  have ha : s.active = L := hr.active
  have hy' : neutral L y := ha ▸ hy
  obtain ⟨h₁,h₂,h₃⟩ := h.forms s.active y hy
  obtain ⟨h₄,h₅⟩ := snapshot_inverse ho hy'
  obtain ⟨h₆,h₇⟩ := hr.new_inv y hy
  have hX : 0 ≤ D.initialState.X D.t y := by
    let f := fun u => 2 * (∑ i, y i * u i) - S45.qform (D.initialState.D D.t) u
    change 0 ≤ sSup {x | ∃ u, x = f u}
    by_cases hb : BddAbove {x | ∃ u, x = f u}
    · exact le_csSup_of_le hb ⟨0,rfl⟩ (by simp [f,S45.qform])
    · rw [Real.sSup_of_not_bddAbove hb]
  have hdiag := hl.charges s.active y D.r z hcP (fun i _ => (h.broad i).1) hr.r_close
  exact hl.form hB hCL.le hC₁ hX (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => by positivity) (Data.lattice_nonneg y)
    h₄ h₅ h₆ h₇ hdiag h₁ h₂ h₃

open Schedule.Replay.Metric in
theorem seed_of_repaired (hd : 1 ≤ d) (hg : 0 < g) (hm : startDepth g ≤ m)
    (hs : initial g m ≤ smallLevel)
    (hD : PhysicalData (g := g) (A := A) W E r p ω D) (ho : Output A T ω D)
    (h : Initial D cP CP cL CL C₀) (hcP : 0 < cP) (hcp : cP ≤ CP)
    (hCL : 0 < CL) (hC₁ : 2*C₀ ≤ C₁) (hB : 0 ≤ B)
    (hr : Repaired B D.t (snapshot D (firstState T ω).live) D.r s z)
    (hl : Loss cP B D.t) :
    Seed E g (cP/2) (2*CP) (cL/4) (2*CL) C₁ (firstState T ω) := by
  have ha : s.active = (firstState T ω).live := hr.active
  have ht := hD.2.2.1
  have hk := first_norm h ho.estimate hr hl
  refine ⟨s,z,ha,?_,ht ▸ hr.damped,?_,ht ▸ hk⟩
  · rw [ha, hr.matrix, grid_identity hm hD]
    exact padM_submatrix _ _
  · have he : stageScale (Scales.factor g) (startDepth g) m = D.t :=
      (start_scale g m).trans ht.symm
    unfold InitialBounds
    dsimp only
    rw [he]
    refine ⟨first_broad h hcP hcp hr hl,hr.rows,hk.trans (by norm_num),hr.kernel,
      ha.symm ▸ ho.active,?_, first_forms h hcP hCL hC₁ hB ho.estimate hr hl⟩
    intro x y
    rw [ha,ht,← Finset.compl_eq_univ_sdiff]
    have hpos : 0 ≤ physicalDistance d m x y := Nat.cast_nonneg _
    have hb : (reach d g m : ℝ) ≤ initial g m ^ (-1.03 : ℝ) := reach_le hd hg hs
    exact le_trans (by linarith) (ho.distance x y)

end Anderson.Scheduling.Recenter
