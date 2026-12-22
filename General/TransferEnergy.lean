module

public import General.TransferCubes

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
theorem local_transfer_decomposition_bound {P I : Type*} [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I] {d : ℕ} {C c t b : ℝ} {dist : P → P → ℝ}
    (cover : TileCover (P := P) (I := I) d t b C dist)
    (q : Sequence P) (blocks : Fin cover.count → Finset ℕ)
    (r : P → ℂ) (res : Finset P)
    (hC : 1 ≤ C) (hc : 0 < c) (ht : 0 < t) (ht1 : t ≤ 1)
    (hb : 0 < b) (hbt : b ≤ t)
    (shell : ShellBounds d C dist)
    (hblocks : ∀ k < q.length, ∃! T, k ∈ blocks T)
    (hblockSub : ∀ T, blocks T ⊆ Finset.range q.length)
    (htile : ∀ k < q.length, ∀ x, q.pivot k = some x → ∀ T, k ∈ blocks T → x ∈ cover.tile T)
    (hdistinct : ∀ k l, k < q.length → l < q.length → ∀ x y,
      q.pivot k = some x → q.pivot l = some y → cover.site x = cover.site y → k = l)
    (tails : TraceTails q t C c r res dist)
    (hstep : ∀ k < q.length,
      (q.stepL t r k).IsSymm ∧ q.stepL t r k *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hbudget : ∀ T, localBudget cover T (q.Jrecord t r (blocks T))
      (q.Lrecord t r (blocks T)) (q.lagRecord t r (blocks T))
      (q.rowRecord t r Finset.univ (blocks T)) (q.rowRecord t r res (blocks T)))
    (u : ℝ) (huDef : u = c * t ^ 3 / 2) (hu : 0 < u) (hu1 : u ≤ 1)
    (α : P → ℝ) (v : I → ℝ) :
    |qform (q.Lrecord t r (Finset.range q.length))
        (fun x => α x + v (cover.site x))| ≤
      (C * power t (delta / 8) +
        2 * C ^ 4 * power t (-C) * Real.exp (-u * power t (-6)) *
          power (u / 2) (-(d : ℝ)) * power (u / 2) (-(d : ℝ) - 2)) *
        (l2sq α + cover.energy v / b) := by
  classical
  let F : P → ℝ := fun x => α x + v (cover.site x)
  let G : Fin cover.count → P → ℝ := fun T =>
    (cover.cube T).extend (fun p => α p.1)
      (localCubeCentered (cover.cube T) v)
  let z := u / 2
  let A := power t (-C)
  let R := power t (-6)
  let S := C * power z (-(d : ℝ))
  let K := C * power z (-(d : ℝ) - 2)
  let far := A * Real.exp (-u * R)
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) hC
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by dsimp [z]; linarith
  have hR : 0 < R := by
    dsimp [R, power]
    exact Real.rpow_pos_of_pos ht _
  have hA : 0 ≤ A := by
    dsimp [A, power]
    exact (Real.rpow_pos_of_pos ht _).le
  have hfar : 0 ≤ far := by dsimp [far]; positivity
  have hS : 0 ≤ S := by
    dsimp [S, power]
    exact mul_nonneg hC0.le (Real.rpow_pos_of_pos hz _).le
  have hK : 0 ≤ K := by
    dsimp [K, power]
    exact mul_nonneg hC0.le (Real.rpow_pos_of_pos hz _).le
  have hcost : 0 ≤ l2sq α + cover.energy v / b := by
    have hE := cover_energy_nonneg cover hC0 hb v
    have hα : 0 ≤ l2sq α := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact add_nonneg hα (div_nonneg hE hb.le)
  have hdecay : -c * t ^ 3 = -(2 * u) := by rw [huDef]; ring
  have hstepTail (T : Fin cover.count) (k : ℕ) (hkT : k ∈ blocks T) :
      |qform (q.stepL t r k) F - qform (q.stepL t r k) (G T)| ≤
        far * ((q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x F) +
          (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) := by
    have hk : k < q.length := Finset.mem_range.1 (hblockSub T hkT)
    cases hpv : q.pivot k with
    | none =>
      simp [Sequence.stepL, hpv, F, G, qform]
    | some x =>
      have hxT := htile k hk x hpv T hkT
      have hagree : ∀ i ∈ cover.inner T, ∀ j ∈ cover.inner T,
          F i - F j = G T i - G T j := by
        intro i hi j hj
        change (α i + v (cover.site i)) - (α j + v (cover.site j)) =
          G T i - G T j
        have ei := local_extended_is_global_split cover T α v i hi
        have ej := local_extended_is_global_split cover T α v j hj
        have ei' : G T i + localCubeMean (cover.cube T) v = F i := by simpa [F] using ei
        have ej' : G T j + localCubeMean (cover.cube T) v = F j := by simpa [F] using ej
        calc
          F i - F j = (G T i + localCubeMean (cover.cube T) v) -
              (G T j + localCubeMean (cover.cube T) v) := by rw [← ei', ← ej']
          _ = G T i - G T j := by ring
      have hbuf : ∀ i j, (i ∉ cover.inner T ∨ j ∉ cover.inner T) →
          R ≤ dist i x + dist j x := by
        intro i j hout
        rcases hout with hi | hj
        · have h := cover.buffer T x hxT i hi
          have hn := shell.nonneg j x
          linarith
        · have h := cover.buffer T x hxT j hj
          have hn := shell.nonneg i x
          linarith
      have hrow : ∀ i, ∑ j, q.stepL t r k i j = 0 := by
        intro i
        have hi := congrFun (hstep k hk).2 i
        simpa [Matrix.mulVec, dotProduct] using hi
      have htail : ∀ i j, i ≠ j → |q.stepL t r k i j| ≤
          A * Real.exp (-(2 * u) * (dist i x + dist j x)) := by
        intro i j hij
        have h := tails.L k hk x hpv i j hij
        rw [hdecay] at h
        simpa [A] using h
      have h := step_tail_weighted dist shell (q.stepL t r k) (hstep k hk).1 hrow
        F (G T) (cover.inner T) hagree A u R hA hu x hbuf htail
      rw [← weightedGraphEnergy_add] at h
      simpa [far] using h
  have hlocalT (T : Fin cover.count) :
      |qform (q.Lrecord t r (blocks T)) (G T)| ≤
        power t (delta / 8) *
          (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) := by
    exact local_block_form_bound (cover.cube T) b (cover.dim T) (cover.coords T)
      (cover.edge_symm T) (q.Lrecord t r (blocks T)) (fun p => α p.1) v
      (power t (delta / 8)) ((hbudget T).2.2.2)
  have hlocalSum :
      (∑ T, |qform (q.Lrecord t r (blocks T)) (G T)|) ≤
        power t (delta / 8) * C * (l2sq α + cover.energy v / b) := by
    calc
      (∑ T, |qform (q.Lrecord t r (blocks T)) (G T)|) ≤
          ∑ T, power t (delta / 8) *
            (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) :=
        Finset.sum_le_sum fun T _ => hlocalT T
      _ = power t (delta / 8) *
            ∑ T, (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) := by
        rw [Finset.mul_sum]
      _ ≤ power t (delta / 8) * (C * (l2sq α + cover.energy v / b)) :=
        mul_le_mul_of_nonneg_left (cover.local_sum α v)
          (Real.rpow_pos_of_pos ht _).le
      _ = _ := by ring
  have hinj : ∀ k l, k < q.length → l < q.length → ∀ x,
      q.pivot k = some x → q.pivot l = some x → k = l := by
    intro k l hk hl x hx hy
    exact hdistinct k l hk hl x x hx hy rfl
  have hFpartition :
      (∑ T, ∑ k ∈ blocks T,
        (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x F)) =
      ∑ k ∈ Finset.range q.length,
        (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x F) :=
    partition_sum q.length blocks hblocks hblockSub _
  have hFpivot :
      (∑ k ∈ Finset.range q.length,
        (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x F)) ≤
      S * graphEnergy dist z F := by
    simpa [S, z] using pivot_weighted_graph_sum_le dist shell q.length q.pivot
      hinj z hz hz1 F
  have hGpivot :
      (∑ T, ∑ k ∈ blocks T,
        (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) ≤
      S * ∑ T, graphEnergy dist z (G T) := by
    calc
      (∑ T, ∑ k ∈ blocks T,
          (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) ≤
        ∑ T, S * graphEnergy dist z (G T) := by
          refine Finset.sum_le_sum fun T _ => ?_
          let pvT : ℕ → Option P := fun k => if k ∈ blocks T then q.pivot k else none
          have hsumTle :
              (∑ k ∈ blocks T,
                (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) ≤
              ∑ k ∈ Finset.range q.length,
                (pvT k).elim 0 (fun x => weightedGraphEnergy dist z x (G T)) := by
            calc
              _ = ∑ k ∈ blocks T,
                    (pvT k).elim 0 (fun x => weightedGraphEnergy dist z x (G T)) := by
                      refine Finset.sum_congr rfl fun k hk => ?_
                      simp [pvT, hk]
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hblockSub T) fun k hk hknot => by
                    simp [pvT, hknot]
          have hinjT : ∀ k l, k < q.length → l < q.length → ∀ x,
              pvT k = some x → pvT l = some x → k = l := by
            intro k l hk hl x hx hy
            have hx' : k ∈ blocks T ∧ q.pivot k = some x := by simpa [pvT] using hx
            have hy' : l ∈ blocks T ∧ q.pivot l = some x := by simpa [pvT] using hy
            exact hdistinct k l hk hl x x hx'.2 hy'.2 rfl
          calc
            (∑ k ∈ blocks T,
                (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) ≤
              ∑ k ∈ Finset.range q.length,
                (pvT k).elim 0 (fun x => weightedGraphEnergy dist z x (G T)) := hsumTle
            _ ≤ S * graphEnergy dist z (G T) := by
              simpa [S, z] using pivot_weighted_graph_sum_le dist shell q.length pvT
                hinjT z hz hz1 (G T)
      _ = S * ∑ T, graphEnergy dist z (G T) := by rw [Finset.mul_sum]
  have hFkernel := kernel_graph_bound_split cover hC0 hb (hbt.trans ht1) z hz hz1 α v
  have hGkernel :
      (∑ T, graphEnergy dist z (G T)) ≤
        C ^ 2 * power z (-(d : ℝ) - 2) *
          ∑ T, (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) := by
    calc
      (∑ T, graphEnergy dist z (G T)) ≤
          ∑ T, C ^ 2 * power z (-(d : ℝ) - 2) *
            (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) :=
        Finset.sum_le_sum fun T _ => local_extension_graph_bound cover T hC0 hb
          (hbt.trans ht1) z hz hz1 α v
      _ = C ^ 2 * power z (-(d : ℝ) - 2) *
          ∑ T, (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) := by
            rw [Finset.mul_sum]
  have hGkernel' :
      (∑ T, graphEnergy dist z (G T)) ≤
        C ^ 3 * power z (-(d : ℝ) - 2) * (l2sq α + cover.energy v / b) := by
    calc
      (∑ T, graphEnergy dist z (G T)) ≤
          C ^ 2 * power z (-(d : ℝ) - 2) *
            ∑ T, (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) := hGkernel
      _ ≤ C ^ 2 * power z (-(d : ℝ) - 2) *
            (C * (l2sq α + cover.energy v / b)) :=
        mul_le_mul_of_nonneg_left (cover.local_sum α v)
          (mul_nonneg (sq_nonneg C) (Real.rpow_pos_of_pos hz _).le)
      _ = _ := by ring
  have hFkernel' : graphEnergy dist z F ≤
      C * power z (-(d : ℝ) - 2) * (l2sq α + cover.energy v / b) := by
    have h := hFkernel
    simpa [F] using h
  have htailSum :
      (∑ T, |qform (q.Lrecord t r (blocks T)) F -
          qform (q.Lrecord t r (blocks T)) (G T)|) ≤
        2 * C ^ 4 * far * power z (-(d : ℝ)) * power z (-(d : ℝ) - 2) *
          (l2sq α + cover.energy v / b) := by
    have hblock (T : Fin cover.count) :
        |qform (q.Lrecord t r (blocks T)) F -
          qform (q.Lrecord t r (blocks T)) (G T)| ≤
        far * ((∑ k ∈ blocks T,
            (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x F)) +
          ∑ k ∈ blocks T,
            (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) := by
      have hformula :
          qform (q.Lrecord t r (blocks T)) F -
              qform (q.Lrecord t r (blocks T)) (G T) =
            ∑ k ∈ blocks T,
              (qform (q.stepL t r k) F - qform (q.stepL t r k) (G T)) := by
        change qform (∑ k ∈ blocks T, q.stepL t r k) F -
          qform (∑ k ∈ blocks T, q.stepL t r k) (G T) = _
        rw [qform_finset_sum, qform_finset_sum, ← Finset.sum_sub_distrib]
      calc
        |qform (q.Lrecord t r (blocks T)) F -
            qform (q.Lrecord t r (blocks T)) (G T)| =
          |∑ k ∈ blocks T,
              (qform (q.stepL t r k) F - qform (q.stepL t r k) (G T))| := by rw [hformula]
        _ ≤ ∑ k ∈ blocks T,
              |qform (q.stepL t r k) F - qform (q.stepL t r k) (G T)| := by
          calc
            |∑ k ∈ blocks T,
                (qform (q.stepL t r k) F - qform (q.stepL t r k) (G T))| =
              ‖∑ k ∈ blocks T,
                (qform (q.stepL t r k) F - qform (q.stepL t r k) (G T))‖ := by
                  rw [Real.norm_eq_abs]
            _ ≤ ∑ k ∈ blocks T,
                ‖qform (q.stepL t r k) F - qform (q.stepL t r k) (G T)‖ := norm_sum_le _ _
            _ = _ := by simp [Real.norm_eq_abs]
        _ ≤ ∑ k ∈ blocks T,
              far * ((q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x F) +
                (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) :=
          Finset.sum_le_sum fun k hk => hstepTail T k hk
        _ = far * ((∑ k ∈ blocks T,
              (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x F)) +
            ∑ k ∈ blocks T,
              (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hsumBlocks :
        (∑ T, |qform (q.Lrecord t r (blocks T)) F -
            qform (q.Lrecord t r (blocks T)) (G T)|) ≤
          ∑ T, far * ((∑ k ∈ blocks T,
              (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x F)) +
            ∑ k ∈ blocks T,
              (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) :=
      Finset.sum_le_sum fun T _ => hblock T
    have hFpart := hFpartition
    have hGpart := hGpivot
    calc
      (∑ T, |qform (q.Lrecord t r (blocks T)) F -
          qform (q.Lrecord t r (blocks T)) (G T)|) ≤
        far * ((∑ T, ∑ k ∈ blocks T,
            (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x F)) +
          ∑ T, ∑ k ∈ blocks T,
            (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) := by
          calc
            _ ≤ ∑ T, far * ((∑ k ∈ blocks T,
                (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x F)) +
              ∑ k ∈ blocks T,
                (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) := hsumBlocks
            _ = _ := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ far * (S * graphEnergy dist z F +
          S * (C ^ 3 * power z (-(d : ℝ) - 2) *
            (l2sq α + cover.energy v / b))) := by
          rw [hFpart]
          apply mul_le_mul_of_nonneg_left _ hfar
          have hGbound :
              (∑ T, ∑ k ∈ blocks T,
                (q.pivot k).elim 0 (fun x => weightedGraphEnergy dist z x (G T))) ≤
              S * (C ^ 3 * power z (-(d : ℝ) - 2) *
                (l2sq α + cover.energy v / b)) :=
            hGpivot.trans (mul_le_mul_of_nonneg_left hGkernel' hS)
          exact add_le_add hFpivot hGbound
      _ ≤ 2 * C ^ 4 * far * power z (-(d : ℝ)) * power z (-(d : ℝ) - 2) *
            (l2sq α + cover.energy v / b) := by
          have hSdef : S = C * power z (-(d : ℝ)) := rfl
          rw [hSdef]
          have hC2 : 1 ≤ C ^ 2 := by
            have h := mul_le_mul hC hC (by norm_num) hC0.le
            nlinarith
          have hCpower : C ^ 2 + C ^ 4 ≤ 2 * C ^ 4 := by
            have h := mul_le_mul_of_nonneg_right hC2 (sq_nonneg C)
            nlinarith
          have hprod : 0 ≤ power z (-(d : ℝ)) *
              power z (-(d : ℝ) - 2) * (l2sq α + cover.energy v / b) := by
            exact mul_nonneg
              (mul_nonneg (Real.rpow_pos_of_pos hz _).le
                (Real.rpow_pos_of_pos hz _).le) hcost
          have hcoef' : (C ^ 2 + C ^ 4) * power z (-(d : ℝ)) *
                power z (-(d : ℝ) - 2) ≤
              2 * C ^ 4 * power z (-(d : ℝ)) * power z (-(d : ℝ) - 2) := by
            calc
              (C ^ 2 + C ^ 4) * power z (-(d : ℝ)) *
                  power z (-(d : ℝ) - 2) ≤
                (2 * C ^ 4 * power z (-(d : ℝ))) *
                  power z (-(d : ℝ) - 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hCpower
                    (Real.rpow_pos_of_pos hz _).le)
                  (Real.rpow_pos_of_pos hz _).le
              _ = _ := by ring
          calc
            far * (C * power z (-(d : ℝ)) * graphEnergy dist z F +
              C * power z (-(d : ℝ)) *
                (C ^ 3 * power z (-(d : ℝ) - 2) *
                  (l2sq α + cover.energy v / b))) ≤
              far * ((C ^ 2 + C ^ 4) * power z (-(d : ℝ)) *
                power z (-(d : ℝ) - 2) * (l2sq α + cover.energy v / b)) := by
                  calc
                    _ ≤ far * (C * power z (-(d : ℝ)) *
                        (C * power z (-(d : ℝ) - 2) *
                          (l2sq α + cover.energy v / b)) +
                      C * power z (-(d : ℝ)) *
                        (C ^ 3 * power z (-(d : ℝ) - 2) *
                          (l2sq α + cover.energy v / b))) := by
                        apply mul_le_mul_of_nonneg_left _ hfar
                        apply add_le_add
                        · exact mul_le_mul_of_nonneg_left hFkernel'
                            (mul_nonneg hC0.le (Real.rpow_pos_of_pos hz _).le)
                        · exact le_of_eq rfl
                    _ = _ := by ring
            _ ≤ far * (2 * C ^ 4 * power z (-(d : ℝ)) *
                power z (-(d : ℝ) - 2) * (l2sq α + cover.energy v / b)) := by
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hcoef' hcost) hfar
            _ = 2 * C ^ 4 * far * power z (-(d : ℝ)) *
                power z (-(d : ℝ) - 2) * (l2sq α + cover.energy v / b) := by ring
  have hpartition :
      q.Lrecord t r (Finset.range q.length) =
        ∑ T, q.Lrecord t r (blocks T) := by
    ext i j
    simp only [Sequence.Lrecord, Matrix.sum_apply]
    exact (partition_sum q.length blocks hblocks hblockSub
      (fun k => q.stepL t r k i j)).symm
  have hformPartition :
      qform (q.Lrecord t r (Finset.range q.length)) F =
        ∑ T, qform (q.Lrecord t r (blocks T)) F := by
    calc
      _ = qform (∑ T, q.Lrecord t r (blocks T)) F := by rw [hpartition]
      _ = _ := qform_sum (fun T => q.Lrecord t r (blocks T)) F
  have htriangle (T : Fin cover.count) :
      |qform (q.Lrecord t r (blocks T)) F| ≤
        |qform (q.Lrecord t r (blocks T)) (G T)| +
          |qform (q.Lrecord t r (blocks T)) F -
            qform (q.Lrecord t r (blocks T)) (G T)| := by
    calc
      |qform (q.Lrecord t r (blocks T)) F| =
          |(qform (q.Lrecord t r (blocks T)) F -
            qform (q.Lrecord t r (blocks T)) (G T)) +
              qform (q.Lrecord t r (blocks T)) (G T)| := by congr 1 <;> ring
      _ ≤ _ := by
        calc
          |(qform (q.Lrecord t r (blocks T)) F -
              qform (q.Lrecord t r (blocks T)) (G T)) +
                qform (q.Lrecord t r (blocks T)) (G T)| =
              ‖(qform (q.Lrecord t r (blocks T)) F -
                qform (q.Lrecord t r (blocks T)) (G T)) +
                  qform (q.Lrecord t r (blocks T)) (G T)‖ := by rw [Real.norm_eq_abs]
          _ ≤ ‖qform (q.Lrecord t r (blocks T)) F -
                qform (q.Lrecord t r (blocks T)) (G T)‖ +
              ‖qform (q.Lrecord t r (blocks T)) (G T)‖ := norm_add_le _ _
          _ = _ := by rw [Real.norm_eq_abs, Real.norm_eq_abs]; ring
  calc
    |qform (q.Lrecord t r (Finset.range q.length)) F| ≤
      ∑ T, |qform (q.Lrecord t r (blocks T)) F| := by
        rw [hformPartition]
        calc
          |∑ T, qform (q.Lrecord t r (blocks T)) F| =
              ‖∑ T, qform (q.Lrecord t r (blocks T)) F‖ := by rw [Real.norm_eq_abs]
          _ ≤ ∑ T, ‖qform (q.Lrecord t r (blocks T)) F‖ := norm_sum_le _ _
          _ = _ := by simp [Real.norm_eq_abs]
    _ ≤ ∑ T, (|qform (q.Lrecord t r (blocks T)) (G T)| +
          |qform (q.Lrecord t r (blocks T)) F -
            qform (q.Lrecord t r (blocks T)) (G T)|) :=
        Finset.sum_le_sum fun T _ => htriangle T
    _ = (∑ T, |qform (q.Lrecord t r (blocks T)) (G T)|) +
          ∑ T, |qform (q.Lrecord t r (blocks T)) F -
            qform (q.Lrecord t r (blocks T)) (G T)| := Finset.sum_add_distrib
    _ ≤ power t (delta / 8) * C * (l2sq α + cover.energy v / b) +
          2 * C ^ 4 * far * power z (-(d : ℝ)) * power z (-(d : ℝ) - 2) *
            (l2sq α + cover.energy v / b) := add_le_add hlocalSum htailSum
    _ = (C * power t (delta / 8) +
          2 * C ^ 4 * power t (-C) * Real.exp (-u * power t (-6)) *
            power (u / 2) (-(d : ℝ)) * power (u / 2) (-(d : ℝ) - 2)) *
          (l2sq α + cover.energy v / b) := by
          dsimp [far, A, R, z]
          ring

theorem tail_transfer_coefficient_small {d : ℕ} {C c : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ t0 > 0, ∀ t, 0 < t → t < t0 →
      2 * C ^ 4 * power t (-C) * Real.exp (-(c * t ^ 3 / 2) * power t (-6)) *
        power (c * t ^ 3 / 4) (-(d : ℝ)) *
        power (c * t ^ 3 / 4) (-(d : ℝ) - 2) ≤ t := by
  let Kc := power (c / 4) (-2)
  let Ctail := 2 * C ^ 2 * (1 + Kc)
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) hC
  obtain ⟨t0, ht0, hsmall⟩ := tail_small (C + 6) Ctail (c / 2) d (by positivity)
  refine ⟨t0, ht0, fun t ht htt => ?_⟩
  let z := c * t ^ 3 / 4
  let R := power t (-6)
  let A := power t (-C)
  let pd := power z (-(d : ℝ))
  have hz : 0 < z := by dsimp [z]; positivity
  have hR : 0 < R := by dsimp [R, power]; exact Real.rpow_pos_of_pos ht _
  have hA : 0 < A := by dsimp [A, power]; exact Real.rpow_pos_of_pos ht _
  have hKc : 0 < Kc := by dsimp [Kc, power]; exact Real.rpow_pos_of_pos (by positivity) _
  have hCtail : 0 < Ctail := by dsimp [Ctail]; positivity
  have hzTail : c / 2 * t ^ 3 / 2 = z := by dsimp [z]; ring
  have hTR : power t (-(C + 6)) = A * R := by
    rw [show -(C + 6) = -C + -6 by ring, power_split ht]
  have hbase : power z (-2) = Kc * R := by
    have hzEq : z = (c / 4) * t ^ 3 := by dsimp [z]; ring
    have hpow : (t ^ 3) ^ (-2 : ℝ) = t ^ (-6 : ℝ) := by
      rw [← Real.rpow_natCast_mul ht.le 3 (-2)]
      norm_num
    rw [hzEq]
    dsimp [power, Kc, R]
    rw [Real.mul_rpow (by positivity) (by positivity), hpow]
  have hpd2 : power z (-(d : ℝ) - 2) = pd * power z (-2) := by
    rw [← power_split hz]
    congr 1
  have hsmall' : (A * R) * Real.exp (-z * R) * (Ctail * pd) ^ 2 ≤ t := by
    have h := hsmall t ht htt
    rw [hzTail, hTR] at h
    exact h
  have hCoeff : 2 * C ^ 4 * Kc ≤ Ctail ^ 2 := by
    have hKle : Kc ≤ (1 + Kc) ^ 2 := by nlinarith [sq_nonneg Kc]
    have hstep := mul_le_mul_of_nonneg_left hKle (by positivity : 0 ≤ 2 * C ^ 4)
    have hstep' : 2 * C ^ 4 * (1 + Kc) ^ 2 ≤ Ctail ^ 2 := by
      dsimp [Ctail]
      nlinarith
    calc
      2 * C ^ 4 * Kc ≤ 2 * C ^ 4 * (1 + Kc) ^ 2 := hstep
      _ ≤ Ctail ^ 2 := hstep'
  have hExp : Real.exp (-(c * t ^ 3 / 2) * R) ≤ Real.exp (-z * R) := by
    apply Real.exp_le_exp.mpr
    have huZ : c * t ^ 3 / 2 = 2 * z := by dsimp [z]; ring
    rw [huZ]
    nlinarith [mul_nonneg hR.le hz.le]
  have hpowpos : 0 ≤ pd ^ 2 := sq_nonneg pd
  have hcoefRest : 0 ≤ (A * R) * Real.exp (-(c * t ^ 3 / 2) * R) * pd ^ 2 := by positivity
  have hExpRest : (A * R) * Real.exp (-(c * t ^ 3 / 2) * R) * pd ^ 2 ≤
      (A * R) * Real.exp (-z * R) * pd ^ 2 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp (mul_nonneg hA.le hR.le)) hpowpos
  calc
    2 * C ^ 4 * power t (-C) * Real.exp (-(c * t ^ 3 / 2) * power t (-6)) *
        power (c * t ^ 3 / 4) (-(d : ℝ)) *
        power (c * t ^ 3 / 4) (-(d : ℝ) - 2) =
      (2 * C ^ 4 * Kc) *
        ((A * R) * Real.exp (-(c * t ^ 3 / 2) * R) * pd ^ 2) := by
          rw [hpd2, hbase]
          dsimp [A, R, pd, z, Kc]
          ring
    _ ≤ Ctail ^ 2 * ((A * R) * Real.exp (-z * R) * pd ^ 2) := by
          exact mul_le_mul hCoeff hExpRest hcoefRest (sq_nonneg Ctail)
    _ = (A * R) * Real.exp (-z * R) * (Ctail * pd) ^ 2 := by ring
    _ ≤ t := hsmall'


end AndersonAC.AgentS45.NoReserve
