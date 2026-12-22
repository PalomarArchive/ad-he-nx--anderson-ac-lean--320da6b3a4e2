module

public import General.TransferEnergy

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu, LocalTransferProof and LocalTransferLProof,
   Apache 2.0. This variant works on arbitrary finite index types and
   concludes the four ambient estimates, with no reserve requirement. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve
open Matrix AndersonAC.S45
open scoped Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 1000000 in
theorem localTransferL_proof : LocalTransferL := by
  intro d C c hC hc
  obtain ⟨tTail, htTail, htailSmall⟩ := tail_transfer_coefficient_small (d := d) hC hc
  obtain ⟨tU, htU, hsmallU⟩ := power_small (e := 3) (by norm_num) (a := 2 / c) (by positivity)
  let C' := C * (C + 1)
  let t0 := min tTail (min tU 1)
  have hC' : 0 < C' := by dsimp [C']; positivity
  have ht0 : 0 < t0 := by dsimp [t0]; positivity
  refine ⟨C', hC', t0, ht0, ?_⟩
  intro U V _ _ _ _ t b θ dist r res cover q blocks D0 ht htt hb hbt hθlo hθhi shell hwf hlive
    hblocks hblockSub htile hdistinct tails hstep hcomp hu0 hrow0 hres0 hbudget
  change t < min tTail (min tU 1) at htt
  have httTail : t < tTail := lt_of_lt_of_le htt (min_le_left _ _)
  have httRest : t < min tU 1 := lt_of_lt_of_le htt (min_le_right _ _)
  have httU : t < tU := lt_of_lt_of_le httRest (min_le_left _ _)
  have httOne : t < 1 := lt_of_lt_of_le httRest (min_le_right _ _)
  have ht1 : t ≤ 1 := le_of_lt httOne
  let u := c * t ^ 3 / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have huDef : u = c * t ^ 3 / 2 := rfl
  have hu1 : u ≤ 1 := by
    have hs := hsmallU t ht httU
    have hp3 : power t 3 = t ^ 3 := by
      show t ^ (3 : ℝ) = t ^ 3
      exact_mod_cast Real.rpow_natCast t 3
    rw [hp3] at hs
    have hm := mul_lt_mul_of_pos_left hs hc
    rw [mul_div_cancel₀ 2 (ne_of_gt hc)] at hm
    dsimp [u]
    linarith
  have htEps : t ≤ power t (delta / 8) :=
    le_power_of_le_one ht ht1 (by norm_num [delta])
  have htailT :
      2 * C ^ 4 * power t (-C) * Real.exp (-u * power t (-6)) *
        power (u / 2) (-(d : ℝ)) * power (u / 2) (-(d : ℝ) - 2) ≤
      power t (delta / 8) := by
    have h := htailSmall t ht httTail
    have huHalf : u / 2 = c * t ^ 3 / 4 := by dsimp [u]; ring
    have huFull : u = c * t ^ 3 / 2 := rfl
    calc
      _ ≤ t := by rw [huFull, huHalf]; exact h
      _ ≤ power t (delta / 8) := htEps
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hsplitBound (α : U → ℝ) (v : V → ℝ) :
      |qform (q.Lrecord t r (Finset.range q.length))
          (fun x => α x + v (cover.site x))| ≤
        (C + 1) * power t (delta / 8) *
          (l2sq α + cover.energy v / b) := by
    have hraw := local_transfer_decomposition_bound cover q blocks r res hC hc ht ht1 hb hbt
      shell hblocks hblockSub htile hdistinct tails hstep hbudget u huDef hu hu1 α v
    have hcost : 0 ≤ l2sq α + cover.energy v / b := by
      have hE := cover_energy_nonneg cover hC0 hb v
      have hα : 0 ≤ l2sq α := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact add_nonneg hα (div_nonneg hE hb.le)
    have hcoef : C * power t (delta / 8) +
        2 * C ^ 4 * power t (-C) * Real.exp (-u * power t (-6)) *
          power (u / 2) (-(d : ℝ)) * power (u / 2) (-(d : ℝ) - 2) ≤
        (C + 1) * power t (delta / 8) := by
      nlinarith [htailT]
    calc
      |qform (q.Lrecord t r (Finset.range q.length))
          (fun x => α x + v (cover.site x))| ≤
        (C * power t (delta / 8) +
          2 * C ^ 4 * power t (-C) * Real.exp (-u * power t (-6)) *
            power (u / 2) (-(d : ℝ)) * power (u / 2) (-(d : ℝ) - 2)) *
            (l2sq α + cover.energy v / b) := hraw
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hcost
  have hB : 0 < (C + 1) * power t (delta / 8) := by
    apply mul_pos
    · linarith
    · exact Real.rpow_pos_of_pos ht _
  intro f
  let SpatialCosts : Set ℝ := {a | ∃ α : U → ℝ, ∃ v : V → ℝ,
    (∀ x, f x = α x + v (cover.site x)) ∧ a = l2sq α + cover.energy v / b}
  have hSpatialNonempty : SpatialCosts.Nonempty := by
    refine ⟨l2sq f + cover.energy (fun _ => 0) / b, f, (fun _ => 0), ?_⟩
    constructor
    · intro x
      simp
    · rfl
  have hSpatialLower : |qform (q.Lrecord t r (Finset.range q.length)) f| /
      ((C + 1) * power t (delta / 8)) ≤ spatialEnergy cover.site b cover.energy f := by
    change |qform (q.Lrecord t r (Finset.range q.length)) f| /
      ((C + 1) * power t (delta / 8)) ≤ sInf SpatialCosts
    apply le_csInf hSpatialNonempty
    intro a ha
    rcases ha with ⟨α, v, hsplit, rfl⟩
    have hdecomp := hsplitBound α v
    have hfun : f = fun x => α x + v (cover.site x) := funext hsplit
    rw [← hfun] at hdecomp
    exact (div_le_iff₀ hB).2 (by simpa [mul_comm] using hdecomp)
  have hformLower :
      spatialEnergy cover.site b cover.energy f / C ≤ qform D0 f := (hcomp f).1
  have hspatialCompare : spatialEnergy cover.site b cover.energy f ≤ C * qform D0 f := by
    have h := (div_le_iff₀ hC0).1 hformLower
    simpa [mul_comm] using h
  have hglobal : |qform (q.Lrecord t r (Finset.range q.length)) f| ≤
      (C + 1) * power t (delta / 8) * spatialEnergy cover.site b cover.energy f := by
    have h := (div_le_iff₀ hB).1 hSpatialLower
    simpa [mul_comm] using h
  have hnonnegB : 0 ≤ (C + 1) * power t (delta / 8) := hB.le
  have hfinal := hglobal.trans
    (mul_le_mul_of_nonneg_left hspatialCompare hnonnegB)
  have hCeq : (C + 1) * power t (delta / 8) * (C * qform D0 f) =
      C' * power t (delta / 8) * qform D0 f := by
    dsimp [C']
    ring
  rw [hCeq] at hfinal
  exact hfinal


end AndersonAC.AgentS45.NoReserve
