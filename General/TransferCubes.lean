module

public import General.TransferEdge

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Adapted from Yao Xu, LocalTransferProof and LocalTransferLProof,
   Apache 2.0. This variant works on arbitrary finite index types and
   concludes the four ambient estimates, with no reserve requirement. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve
open Matrix AndersonAC.S45
open scoped Matrix.Norms.L2Operator BigOperators

def graphEnergy {P : Type*} [Fintype P] (dist : P → P → ℝ) (u : ℝ)
    (f : P → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, Real.exp (-u * dist i j) * (f i - f j) ^ 2

def weightedGraphEnergy {P : Type*} [Fintype P] (dist : P → P → ℝ) (u : ℝ)
    (x : P) (f : P → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j,
    Real.exp (-u * dist i j) * Real.exp (-u * dist i x) * (f i - f j) ^ 2

theorem weightedGraphEnergy_add {P : Type*} [Fintype P]
    (dist : P → P → ℝ) (u : ℝ) (x : P) (f g : P → ℝ) :
    weightedGraphEnergy dist u x f + weightedGraphEnergy dist u x g =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        Real.exp (-u * dist i j) * Real.exp (-u * dist i x) *
          ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by
  unfold weightedGraphEnergy
  have hsum :
      (∑ i, ∑ j, Real.exp (-u * dist i j) * Real.exp (-u * dist i x) *
          (f i - f j) ^ 2) +
        (∑ i, ∑ j, Real.exp (-u * dist i j) * Real.exp (-u * dist i x) *
          (g i - g j) ^ 2) =
      ∑ i, ∑ j, Real.exp (-u * dist i j) * Real.exp (-u * dist i x) *
        ((f i - f j) ^ 2 + (g i - g j) ^ 2) := by
    calc
      _ = ∑ i, ((∑ j, Real.exp (-u * dist i j) * Real.exp (-u * dist i x) *
            (f i - f j) ^ 2) +
          ∑ j, Real.exp (-u * dist i j) * Real.exp (-u * dist i x) *
            (g i - g j) ^ 2) := by rw [← Finset.sum_add_distrib]
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  rw [← hsum]
  ring

theorem pivot_weighted_graph_sum_le {P : Type*} [Fintype P]
    {d : ℕ} {C : ℝ} (dist : P → P → ℝ) (shell : ShellBounds d C dist)
    (len : ℕ) (pv : ℕ → Option P)
    (hinj : ∀ k l, k < len → l < len → ∀ x, pv k = some x → pv l = some x → k = l)
    (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (f : P → ℝ) :
    (∑ k ∈ Finset.range len, (pv k).elim 0 (fun x => weightedGraphEnergy dist u x f)) ≤
      (C * power u (-(d : ℝ))) * graphEnergy dist u f := by
  classical
  have hpoint (k : ℕ) :
      (pv k).elim 0 (fun x => weightedGraphEnergy dist u x f) =
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          Real.exp (-u * dist i j) * (f i - f j) ^ 2 *
            (pv k).elim 0 (fun x => Real.exp (-u * dist i x)) := by
    cases hpv : pv k with
    | none => simp [hpv, weightedGraphEnergy]
    | some x =>
      simp [hpv, weightedGraphEnergy, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  have hPivot (i : P) :
      (∑ k ∈ Finset.range len, (pv k).elim 0 (fun x => Real.exp (-u * dist i x))) ≤
        C * power u (-(d : ℝ)) := by
    calc
      _ ≤ ∑ x, Real.exp (-u * dist i x) :=
        pivot_sum len pv hinj _ (fun x => (Real.exp_pos _).le)
      _ ≤ C * power u (-(d : ℝ)) := shell.count u hu hu1 i
  calc
    (∑ k ∈ Finset.range len, (pv k).elim 0 (fun x => weightedGraphEnergy dist u x f))
        = (1 / 2 : ℝ) * ∑ k ∈ Finset.range len, ∑ i, ∑ j,
            Real.exp (-u * dist i j) * (f i - f j) ^ 2 *
              (pv k).elim 0 (fun x => Real.exp (-u * dist i x)) := by
          simp_rw [hpoint]
          rw [← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j,
          Real.exp (-u * dist i j) * (f i - f j) ^ 2 *
            ∑ k ∈ Finset.range len, (pv k).elim 0 (fun x => Real.exp (-u * dist i x)) := by
          congr 1
          calc
            (∑ k ∈ Finset.range len, ∑ i, ∑ j,
                Real.exp (-u * dist i j) * (f i - f j) ^ 2 *
                  (pv k).elim 0 (fun x => Real.exp (-u * dist i x)))
                = ∑ i, ∑ k ∈ Finset.range len, ∑ j,
                    Real.exp (-u * dist i j) * (f i - f j) ^ 2 *
                      (pv k).elim 0 (fun x => Real.exp (-u * dist i x)) := by
                    rw [Finset.sum_comm]
            _ = ∑ i, ∑ j, ∑ k ∈ Finset.range len,
                    Real.exp (-u * dist i j) * (f i - f j) ^ 2 *
                      (pv k).elim 0 (fun x => Real.exp (-u * dist i x)) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.sum_comm]
            _ = ∑ i, ∑ j,
                  Real.exp (-u * dist i j) * (f i - f j) ^ 2 *
                    ∑ k ∈ Finset.range len, (pv k).elim 0 (fun x => Real.exp (-u * dist i x)) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * ∑ i, ∑ j,
          Real.exp (-u * dist i j) * (f i - f j) ^ 2 * (C * power u (-(d : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hPivot i)
            (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    _ = (C * power u (-(d : ℝ))) * graphEnergy dist u f := by
          simp [graphEnergy, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

theorem local_coordinates_B_mulVec {P I : Type*} [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I] (Q : LocalCube P I) (b : ℝ) (h : ℕ)
    (a : LocalCoordinates Q b h) (w : Fin h → ℝ) :
    a.B *ᵥ w = Q.extend (fun i => (a.alpha *ᵥ w) i) (fun i => (a.potential *ᵥ w) i) := by
  classical
  funext x
  by_cases hx : x ∈ Q.ports
  · simp [LocalCoordinates.B, LocalCube.extend, Matrix.mulVec, dotProduct, hx]
    have hmean :
        (∑ j, (Q.cutoff (Q.site x) * ∑ i : Q.outer, a.potential i j) *
            (Q.outer.card : ℝ)⁻¹ * w j) =
          Q.cutoff (Q.site x) * (Q.outer.card : ℝ)⁻¹ *
            ∑ i : Q.outer, ∑ j, a.potential i j * w j := by
      calc
        _ = Q.cutoff (Q.site x) *
              ∑ j, ((∑ i : Q.outer, a.potential i j) * (Q.outer.card : ℝ)⁻¹ * w j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
        _ = Q.cutoff (Q.site x) *
              ∑ j, ((∑ i : Q.outer, a.potential i j * w j) * (Q.outer.card : ℝ)⁻¹) := by
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                calc
                  (∑ i : Q.outer, a.potential i j) * (Q.outer.card : ℝ)⁻¹ * w j =
                      ((∑ i : Q.outer, a.potential i j) * w j) * (Q.outer.card : ℝ)⁻¹ := by ring
                  _ = (∑ i : Q.outer, a.potential i j * w j) * (Q.outer.card : ℝ)⁻¹ := by
                      rw [Finset.sum_mul]
        _ = Q.cutoff (Q.site x) *
              ((∑ j, ∑ i : Q.outer, a.potential i j * w j) * (Q.outer.card : ℝ)⁻¹) := by
                rw [Finset.sum_mul]
        _ = Q.cutoff (Q.site x) *
              ((∑ i : Q.outer, ∑ j, a.potential i j * w j) * (Q.outer.card : ℝ)⁻¹) := by
                congr 2
                rw [Finset.sum_comm]
        _ = Q.cutoff (Q.site x) * (Q.outer.card : ℝ)⁻¹ *
              ∑ i : Q.outer, ∑ j, a.potential i j * w j := by ring
    have hExpand :
        (∑ j, (Q.cutoff (Q.site x) *
          (a.alpha ⟨x, hx⟩ j +
            a.potential ⟨Q.site x, (Finset.mem_filter.mp hx).2⟩ j -
            (∑ i : Q.outer, a.potential i j) / Q.outer.card) * w j)) =
          (∑ j, Q.cutoff (Q.site x) * a.alpha ⟨x, hx⟩ j * w j) +
          (∑ j, Q.cutoff (Q.site x) * a.potential ⟨Q.site x, (Finset.mem_filter.mp hx).2⟩ j * w j) -
          (∑ j, Q.cutoff (Q.site x) * ((∑ i : Q.outer, a.potential i j) / Q.outer.card) * w j) := by
      calc
        _ = ∑ j, (Q.cutoff (Q.site x) * a.alpha ⟨x, hx⟩ j * w j +
            Q.cutoff (Q.site x) * a.potential ⟨Q.site x, (Finset.mem_filter.mp hx).2⟩ j * w j -
            Q.cutoff (Q.site x) * ((∑ i : Q.outer, a.potential i j) / Q.outer.card) * w j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hmeanDiv :
        (∑ j, Q.cutoff (Q.site x) * ((∑ i : Q.outer, a.potential i j) / Q.outer.card) * w j) =
          Q.cutoff (Q.site x) / Q.outer.card *
            ∑ i : Q.outer, ∑ j, a.potential i j * w j := by
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmean
    have hAlpha :
        (∑ j, Q.cutoff (Q.site x) * a.alpha ⟨x, hx⟩ j * w j) =
          Q.cutoff (Q.site x) * ∑ j, a.alpha ⟨x, hx⟩ j * w j := by
      calc
        _ = ∑ j, Q.cutoff (Q.site x) * (a.alpha ⟨x, hx⟩ j * w j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = _ := by rw [Finset.mul_sum]
    have hPotential :
        (∑ j, Q.cutoff (Q.site x) * a.potential ⟨Q.site x, (Finset.mem_filter.mp hx).2⟩ j * w j) =
          Q.cutoff (Q.site x) * ∑ j, a.potential ⟨Q.site x, (Finset.mem_filter.mp hx).2⟩ j * w j := by
      calc
        _ = ∑ j, Q.cutoff (Q.site x) *
              (a.potential ⟨Q.site x, (Finset.mem_filter.mp hx).2⟩ j * w j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = _ := by rw [Finset.mul_sum]
    have hattach :
        (∑ i : Q.outer, ∑ j, a.potential i j * w j) =
          ∑ i ∈ Q.outer.attach, ∑ j, a.potential i j * w j := by
      let F : I → ℝ := fun i => if hi : i ∈ Q.outer then
        ∑ j, a.potential ⟨i, hi⟩ j * w j else 0
      have h1 : (∑ i : Q.outer, ∑ j, a.potential i j * w j) =
          ∑ i ∈ Q.outer, F i := by
        simpa [F] using (Finset.sum_coe_sort Q.outer F)
      have h2 : (∑ i ∈ Q.outer.attach, ∑ j, a.potential i j * w j) =
          ∑ i ∈ Q.outer, F i := by
        simpa [F] using (Finset.sum_attach Q.outer F)
      exact h1.trans h2.symm
    calc
      _ = _ := hExpand
      _ = _ := by
        rw [hmeanDiv, hAlpha, hPotential, hattach]
        ring
  · simp [LocalCoordinates.B, LocalCube.extend, Matrix.mulVec, dotProduct, hx]

def localCubeMean {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
    (Q : LocalCube P I) (v : I → ℝ) : ℝ :=
  (∑ i : Q.outer, v i) / Q.outer.card

def localCubeCentered {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
    (Q : LocalCube P I) (v : I → ℝ) : Q.outer → ℝ :=
  fun i => v i - localCubeMean Q v

theorem localCubeCentered_neutral {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
    (Q : LocalCube P I) (v : I → ℝ) : neutral (localCubeCentered Q v) := by
  classical
  have hconst : (∑ i : Q.outer, localCubeMean Q v) =
      (Q.outer.card : ℝ) * localCubeMean Q v := by
    simp [Finset.sum_const, nsmul_eq_mul]
  by_cases hcard : Q.outer.card = 0
  · have hempty : Q.outer = ∅ := Finset.card_eq_zero.mp hcard
    unfold neutral localCubeCentered
    rw [hempty]
    simp [localCubeMean]
  · have hcast : (Q.outer.card : ℝ) ≠ 0 := by exact_mod_cast hcard
    change (∑ i : Q.outer, (v i - localCubeMean Q v)) = 0
    rw [Finset.sum_sub_distrib, hconst]
    simp only [localCubeMean]
    rw [mul_div_cancel₀ _ hcast]
    ring

theorem local_cube_coordinates {P I : Type*} [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I] (Q : LocalCube P I) (b : ℝ) (h : ℕ)
    (a : LocalCoordinates Q b h) (hedge : Q.edge.IsSymm)
    (α : Q.ports → ℝ) (v : I → ℝ) :
    ∃ w : Fin h → ℝ,
      a.B *ᵥ w = Q.extend α (localCubeCentered Q v) ∧
      l2sq w = Q.energy b α (fun i => v i) := by
  let vT : Q.outer → ℝ := localCubeCentered Q v
  have hneutral : neutral vT := localCubeCentered_neutral Q v
  obtain ⟨w, hα, hv⟩ := a.complete α vT hneutral
  have hB := local_coordinates_B_mulVec Q b h a w
  rw [hα, hv] at hB
  have hnorm := a.normalized w
  rw [hα, hv] at hnorm
  have hshift :
      qform (laplacian Q.edge) (localCubeCentered Q v) =
        qform (laplacian Q.edge) (fun i : Q.outer => v i) := by
    change qform (laplacian Q.edge) (fun i : Q.outer => v i - localCubeMean Q v) = _
    exact qform_laplacian_sub_const Q.edge hedge (fun i : Q.outer => v i)
      (localCubeMean Q v)
  have henergy : Q.energy b α vT = Q.energy b α (fun i => v i) := by
    simp only [LocalCube.energy]
    rw [hshift]
  refine ⟨w, hB, ?_⟩
  calc l2sq w = Q.energy b α vT := hnorm.symm
    _ = Q.energy b α (fun i => v i) := henergy

theorem local_block_form_bound {P I : Type*} [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I] (Q : LocalCube P I) (b : ℝ) (h : ℕ)
    (a : LocalCoordinates Q b h) (hedge : Q.edge.IsSymm) (L : RMat P)
    (α : Q.ports → ℝ) (v : I → ℝ) (ε : ℝ)
    (hbudget : ‖pullback a.B L‖ ≤ ε) :
    |qform L (Q.extend α (localCubeCentered Q v))| ≤ ε * Q.energy b α (fun i => v i) := by
  obtain ⟨w, hB, henergy⟩ := local_cube_coordinates Q b h a hedge α v
  calc
    |qform L (Q.extend α (localCubeCentered Q v))| =
        |qform (pullback a.B L) w| := by rw [← hB, ← qform_pullback]
    _ ≤ ‖pullback a.B L‖ * l2sq w := qform_abs_le_opNorm _ _
    _ ≤ ε * l2sq w := mul_le_mul_of_nonneg_right hbudget
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ε * Q.energy b α (fun i => v i) := by rw [henergy]

theorem local_extended_is_global_split {P I : Type*} [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I] {d : ℕ} {t b C : ℝ} {dist : P → P → ℝ}
    (cover : TileCover (P := P) (I := I) d t b C dist) (T : Fin cover.count)
    (α : P → ℝ) (v : I → ℝ) :
    ∀ x ∈ cover.inner T,
      (cover.cube T).extend (fun p => α p.1)
        (localCubeCentered (cover.cube T) v) x +
          localCubeMean (cover.cube T) v = α x + v (cover.site x) := by
  intro x hx
  let Q := cover.cube T
  have hxInner : x ∈ cover.inner T := hx
  have hxPort : x ∈ Q.ports := (cover.inside T).2 hxInner
  have hxOuter : Q.site x ∈ Q.outer := (Finset.mem_filter.mp hxPort).2
  have hsite : Q.site x = cover.site x := congrFun (cover.same_site T) x
  have hsumcenter : ∑ i : Q.outer, localCubeCentered Q v i = 0 := by
    simpa [neutral] using localCubeCentered_neutral Q v
  change Q.extend (fun p => α p.1) (localCubeCentered Q v) x +
    localCubeMean Q v = α x + v (cover.site x)
  rw [LocalCube.extend, dif_pos hxPort, cover.cutoff_one T x hxInner, one_mul]
  rw [hsumcenter]
  simp only [localCubeCentered, localCubeMean, Subtype.coe_mk]
  rw [hsite]
  ring

theorem tile_energy_nonneg {P I : Type*} [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I] {d : ℕ} {t b C : ℝ} {dist : P → P → ℝ}
    (cover : TileCover (P := P) (I := I) d t b C dist) (T : Fin cover.count)
    (α : P → ℝ) (v : I → ℝ) :
    0 ≤ (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) := by
  obtain ⟨w, _, hnorm⟩ := local_cube_coordinates (cover.cube T) b (cover.dim T)
    (cover.coords T) (cover.edge_symm T) (fun p => α p.1) v
  rw [← hnorm]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cover_energy_nonneg {P I : Type*} [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I] {d : ℕ} {t b C : ℝ} {dist : P → P → ℝ}
    (cover : TileCover (P := P) (I := I) d t b C dist)
    (hC : 0 < C) (hb : 0 < b) (v : I → ℝ) : 0 ≤ cover.energy v := by
  have hsum : 0 ≤ ∑ T, (cover.cube T).energy b (fun _ => 0) (fun i => v i.1) :=
    Finset.sum_nonneg fun T _ => tile_energy_nonneg cover T (fun _ => 0) v
  have hlocal := cover.local_sum (fun _ => 0) v
  have hprod : 0 ≤ C * (cover.energy v / b) := by
    have h := hsum.trans hlocal
    simpa [l2sq] using h
  by_contra hnot
  have hneg : cover.energy v < 0 := lt_of_not_ge hnot
  have hdiv : cover.energy v / b < 0 := div_neg_of_neg_of_pos hneg hb
  have hprodNeg : C * (cover.energy v / b) < 0 := mul_neg_of_pos_of_neg hC hdiv
  exact (not_lt_of_ge hprod) hprodNeg

theorem power_neg_dim_le {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (d : ℕ) :
    power u (-(d : ℝ)) ≤ power u (-(d : ℝ) - 2) := by
  have hsplit : power u (-(d : ℝ)) =
      power u (-(d : ℝ) - 2) * power u 2 := by
    rw [← power_split hu]
    congr 1
    ring
  have hpow : power u 2 = u ^ 2 := by
    show u ^ (2 : ℝ) = u ^ 2
    exact_mod_cast Real.rpow_natCast u 2
  have hpow1 : power u 2 ≤ 1 := by
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_right hu1 hu.le
    nlinarith
  calc
    power u (-(d : ℝ)) = power u (-(d : ℝ) - 2) * power u 2 := hsplit
    _ ≤ power u (-(d : ℝ) - 2) * 1 :=
      mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg hu.le _)
    _ = power u (-(d : ℝ) - 2) := by ring

theorem kernel_graph_bound_split {P I : Type*} [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I] {d : ℕ} {t b C : ℝ} {dist : P → P → ℝ}
    (cover : TileCover (P := P) (I := I) d t b C dist)
    (hC : 0 < C) (hb : 0 < b) (hb1 : b ≤ 1)
    (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (α : P → ℝ) (v : I → ℝ) :
    graphEnergy dist u (fun x => α x + v (cover.site x)) ≤
      C * power u (-(d : ℝ) - 2) * (l2sq α + cover.energy v / b) := by
  have hE0 : 0 ≤ cover.energy v := cover_energy_nonneg cover hC hb v
  have hEdiv : cover.energy v ≤ cover.energy v / b := by
    apply (le_div_iff₀ hb).2
    have hmul := mul_le_mul_of_nonneg_left hb1 hE0
    nlinarith
  have hα0 : 0 ≤ l2sq α := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpower := power_neg_dim_le hu hu1 d
  have hkernel := cover.kernel_energy u hu hu1 α v
  have hkernel' : graphEnergy dist u (fun x => α x + v (cover.site x)) ≤
      C * (power u (-(d : ℝ)) * l2sq α +
        power u (-(d : ℝ) - 2) * cover.energy v) := by
    unfold graphEnergy
    calc
      (1 / 2 : ℝ) * ∑ i, ∑ j,
          Real.exp (-u * dist i j) * ((α i + v (cover.site i)) -
            (α j + v (cover.site j))) ^ 2 =
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          Real.exp (-u * dist i j) *
            (α i + v (cover.site i) - α j - v (cover.site j)) ^ 2 := by
          apply congrArg (fun z : ℝ => (1 / 2 : ℝ) * z)
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
      _ ≤ C * (power u (-(d : ℝ)) * l2sq α +
          power u (-(d : ℝ) - 2) * cover.energy v) := hkernel
  calc
    graphEnergy dist u (fun x => α x + v (cover.site x)) ≤
        C * (power u (-(d : ℝ)) * l2sq α +
          power u (-(d : ℝ) - 2) * cover.energy v) := hkernel'
    _ ≤ C * (power u (-(d : ℝ) - 2) * l2sq α +
          power u (-(d : ℝ) - 2) * (cover.energy v / b)) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact add_le_add
          (mul_le_mul_of_nonneg_right hpower hα0)
          (mul_le_mul_of_nonneg_left hEdiv (Real.rpow_nonneg hu.le _))
    _ = C * power u (-(d : ℝ) - 2) *
          (l2sq α + cover.energy v / b) := by ring

theorem local_extension_graph_bound {P I : Type*} [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I] {d : ℕ} {t b C : ℝ} {dist : P → P → ℝ}
    (cover : TileCover (P := P) (I := I) d t b C dist) (T : Fin cover.count)
    (hC : 0 < C) (hb : 0 < b) (hb1 : b ≤ 1)
    (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (α : P → ℝ) (v : I → ℝ) :
    graphEnergy dist u
      ((cover.cube T).extend (fun p => α p.1)
        (localCubeCentered (cover.cube T) v)) ≤
      C ^ 2 * power u (-(d : ℝ) - 2) *
        (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) := by
  obtain ⟨w, hBw, henergy⟩ := local_cube_coordinates (cover.cube T) b
    (cover.dim T) (cover.coords T) (cover.edge_symm T) (fun p => α p.1) v
  obtain ⟨α', v', hdecomp, hcost⟩ := cover.local_split T w
  have hglobal : ∀ x,
      (cover.cube T).extend (fun p => α p.1)
        (localCubeCentered (cover.cube T) v) x = α' x + v' (cover.site x) := by
    intro x
    rw [← hBw]
    rw [hdecomp x]
  have hsplit := kernel_graph_bound_split cover hC hb hb1 u hu hu1 α' v'
  have hcost' : l2sq α' + cover.energy v' / b ≤
      C * (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) := by
    calc
      l2sq α' + cover.energy v' / b ≤ C * l2sq w := hcost
      _ = C * (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) := by rw [henergy]
  have hcoef : 0 ≤ C * power u (-(d : ℝ) - 2) :=
    mul_nonneg hC.le (Real.rpow_pos_of_pos hu _).le
  calc
    graphEnergy dist u
        ((cover.cube T).extend (fun p => α p.1)
          (localCubeCentered (cover.cube T) v)) =
        graphEnergy dist u (fun x => α' x + v' (cover.site x)) := by
          congr 1
          funext x
          exact hglobal x
    _ ≤ C * power u (-(d : ℝ) - 2) * (l2sq α' + cover.energy v' / b) := hsplit
    _ ≤ C * power u (-(d : ℝ) - 2) *
          (C * (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1)) :=
        mul_le_mul_of_nonneg_left hcost' hcoef
    _ = C ^ 2 * power u (-(d : ℝ) - 2) *
          (cover.cube T).energy b (fun p => α p.1) (fun i => v i.1) := by ring


end AndersonAC.AgentS45.NoReserve
