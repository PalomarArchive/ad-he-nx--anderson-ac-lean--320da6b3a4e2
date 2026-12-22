module

public import AndersonAC.S45.SingleDeletionProof
public import AndersonAC.S45.SweepEndpointProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Adapted from Yao Xu, AgentS78/Construction/TileCoreA3b (Apache 2.0).
A one-port deletion preserves the Ward identity. Reindex its lag by the surviving sites. -/
noncomputable section
namespace AndersonAC.AgentS45.NoReserve.Trace
open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
set_option maxHeartbeats 1500000

variable {P_port : Type*} [Fintype P_port] [DecidableEq P_port]

theorem state_ext {ι : Type*} {s1 s2 : S45.State ι} (hg : s1.g = s2.g) (hr : s1.r = s2.r) :
    s1 = s2 := by
  cases s1; cases s2; congr

/-- Equivalence between `b.live` and `S45.survivors ⟨x, hx⟩` when `b.live = a.live.erase x`. -/
def stepLiveEquiv {a b : S45.LiveState P_port} {x : P_port}
    (hx : x ∈ a.live) (hsurv : b.live = a.live.erase x) :
    b.live ≃ S45.survivors (⟨x, hx⟩ : a.live) where
  toFun i :=
    have hi : i.1 ∈ a.live.erase x := hsurv ▸ i.2
    ⟨⟨i.1, Finset.mem_of_mem_erase hi⟩,
      Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hi)
        (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
  invFun j := ⟨j.1.1, by
    rw [hsurv]
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp j.2).1 (Subtype.ext h), j.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem stepRel_state_eq_reindex {t : ℝ} {r : P_port → ℂ} {a b : S45.LiveState P_port}
    {x : P_port} {ξ : ℝ} (hrel : S45.StepRel t r a b x ξ) :
    b.state r = AgentS45.State.reindex (stepLiveEquiv hrel.pivot_live hrel.survivors)
      (S45.deleteState t (a.state r) ⟨x, hrel.pivot_live⟩ ξ) := by
  apply state_ext
  · ext i j
    have hg := congrFun (congrFun hrel.update i.1) j.1
    change b.g i.1 j.1 = _
    rw [hg]
    simp [AgentS45.State.reindex, stepLiveEquiv, S45.deleteState, S45.LiveState.state,
      S45.restrict, S45.mask, S45.pad, Matrix.submatrix_apply, i.2, j.2]
    rfl
  · ext i
    rfl

lemma ward_polar_identity (gij a zi zj : ℂ) :
    (gij.im : ℂ) - a * zi * (zj.im : ℂ) - star a * star zj * (zi.im : ℂ) +
      ((-a.im : ℝ) : ℂ) * zi * star zj = ((gij - a * zi * zj).im : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem deleteState_ward (t : ℝ) (s : S45.State P_port) (x : P_port) (ξ : ℝ) (ht : 0 < t)
    (hsym : s.g.IsSymm) (hw : s.ward t)
    (hden : 1 + ((ξ : ℂ) + t * s.r x) * s.g x x ≠ 0) :
    (S45.deleteState t s x ξ).ward t := by
  classical
  let s' := S45.deleteState t s x ξ
  let c : ℂ := (ξ : ℂ) + t * s.r x
  let d : ℂ := 1 + c * s.g x x
  let a : ℂ := c / d
  have hsqrt_pos : (Real.sqrt t : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 ht))
  have hdne : d ≠ 0 := hden
  have hcim : c.im = t * s.p x := by
    simp [c, S45.State.p, Complex.add_im, Complex.mul_im]
  have hscalar := AgentS45.scalar_ward_coeff t (s.p x) (s.q x) c d (s.g x x)
    hcim (by simp [S45.State.q]) rfl hdne
  have halphaNorm : Complex.normSq a = Complex.normSq c / Complex.normSq d := by
    simp [a]
  have hcoeffBase : Complex.normSq a * s.q x - t * s.p x / Complex.normSq d = -a.im := by
    rw [halphaNorm]; linarith [hscalar]
  have hfactor : 1 - a * s.g x x = d⁻¹ := by
    dsimp [a]; field_simp [hdne]; dsimp [d]; ring
  have hupdate : ∀ i j : S45.survivors x,
      s'.h t i j = s.h t i.1 j.1 - S45.gamma t s x ξ * s.h t i.1 x * s.h t x j.1 := by
    intro i j
    change (Real.sqrt t : ℂ) *
        (s.g i.1 j.1 - ((ξ : ℂ) + t * s.r x) * s.g i.1 x * s.g x j.1 /
          (1 + ((ξ : ℂ) + t * s.r x) * s.g x x)) =
      (Real.sqrt t : ℂ) * s.g i.1 j.1 -
        (((ξ : ℂ) + t * s.r x) /
          ((Real.sqrt t : ℂ) * (1 + ((ξ : ℂ) + t * s.r x) * s.g x x))) *
          ((Real.sqrt t : ℂ) * s.g i.1 x) * ((Real.sqrt t : ℂ) * s.g x j.1)
    field_simp [hden, hsqrt_pos]
  ext i j
  change ((s'.h t * Matrix.diagonal (fun k => (s'.p k : ℂ))) * (s'.h t)ᴴ) i j =
    S45.matrixIm s'.g i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, S45.matrixIm]
  let zi : ℂ := s.g i.1 x
  let zj : ℂ := s.g j.1 x
  let bi : ℂ := a * zi
  let bj : ℂ := a * zj
  let Hi : P_port → ℂ := fun k => s.h t i.1 k - bi * s.h t x k
  let Hj : P_port → ℂ := fun k => s.h t j.1 k - bj * s.h t x k
  have hsymxj : s.g x j.1 = zj := hsym.apply j.1 x
  have hcoeff_i : S45.gamma t s x ξ * s.h t i.1 x = bi := by
    dsimp [S45.gamma, a, bi, c, d, zi, S45.State.h]
    field_simp [hden, hsqrt_pos]
  have hcoeff_j : S45.gamma t s x ξ * s.h t j.1 x = bj := by
    dsimp [S45.gamma, a, bj, c, d, zj, S45.State.h]
    field_simp [hden, hsqrt_pos]
  have hHi (k : S45.survivors x) : s'.h t i k = Hi k.1 := by
    dsimp [Hi]; rw [hupdate i k, hcoeff_i]
  have hHj (k : S45.survivors x) : s'.h t j k = Hj k.1 := by
    dsimp [Hj]; rw [hupdate j k, hcoeff_j]
  have hHx (z : ℂ) : (Real.sqrt t : ℂ) * z - (a * z) * ((Real.sqrt t : ℂ) * s.g x x) =
      (Real.sqrt t : ℂ) * z / d := by
    calc (Real.sqrt t : ℂ) * z - (a * z) * ((Real.sqrt t : ℂ) * s.g x x)
        = (Real.sqrt t : ℂ) * z * (1 - a * s.g x x) := by ring
      _ = (Real.sqrt t : ℂ) * z * d⁻¹ := by rw [hfactor]
      _ = (Real.sqrt t : ℂ) * z / d := by simp [div_eq_mul_inv]
  have hHix : Hi x = (Real.sqrt t : ℂ) * zi / d := hHx zi
  have hHjx : Hj x = (Real.sqrt t : ℂ) * zj / d := hHx zj
  have hsplit : (∑ k : S45.survivors x, s'.h t i k * (s'.p k : ℂ) * star (s'.h t j k)) =
      (∑ k : P_port, Hi k * (s.p k : ℂ) * star (Hj k)) - Hi x * (s.p x : ℂ) * star (Hj x) := by
    rw [show (∑ k : S45.survivors x, s'.h t i k * (s'.p k : ℂ) * star (s'.h t j k)) =
      ∑ k : S45.survivors x, Hi k.1 * (s.p k.1 : ℂ) * star (Hj k.1) from
      Finset.sum_congr rfl fun k _ => by rw [hHi k, hHj k]; rfl]
    exact AgentS45.sum_survivors_sub x (fun k => Hi k * (s.p k : ℂ) * star (Hj k))
  have hfull : (∑ k : P_port, Hi k * (s.p k : ℂ) * star (Hj k)) =
      (s.g i.1 j.1).im - bi * (s.g x j.1).im - star bj * (s.g i.1 x).im +
        bi * star bj * (s.q x : ℂ) := by
    have hterm (k : P_port) : Hi k * (s.p k : ℂ) * star (Hj k) =
        s.h t i.1 k * (s.p k : ℂ) * star (s.h t j.1 k) -
          bi * (s.h t x k * (s.p k : ℂ) * star (s.h t j.1 k)) -
          star bj * (s.h t i.1 k * (s.p k : ℂ) * star (s.h t x k)) +
          bi * star bj * (s.h t x k * (s.p k : ℂ) * star (s.h t x k)) := by
      simp only [Hi, Hj, star_sub, star_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      AgentS45.ward_entry_h t s hw i.1 j.1, AgentS45.ward_entry_h t s hw x j.1,
      AgentS45.ward_entry_h t s hw i.1 x, AgentS45.ward_entry_h t s hw x x]
    rfl
  have hdel : Hi x * (s.p x : ℂ) * star (Hj x) =
      ((t * s.p x / Complex.normSq d : ℝ) : ℂ) * zi * star zj := by
    rw [hHix, hHjx, star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hsqt : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt ht.le
    have hdd : d * (starRingEnd ℂ) d = (Complex.normSq d : ℂ) := Complex.mul_conj d
    calc ((Real.sqrt t : ℂ) * zi / d) * (s.p x : ℂ) * ((starRingEnd ℂ) zj * (Real.sqrt t : ℂ) / (starRingEnd ℂ) d)
        = ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) * (s.p x : ℂ) / (d * (starRingEnd ℂ) d) * zi * (starRingEnd ℂ) zj := by ring
      _ = (t : ℂ) * (s.p x : ℂ) / (Complex.normSq d : ℂ) * zi * star zj := by
          rw [hsqt, hdd, Complex.star_def]
      _ = ((t * s.p x / Complex.normSq d : ℝ) : ℂ) * zi * star zj := by push_cast; ring
  have hbibj : bi * star bj * (s.q x : ℂ) =
      ((Complex.normSq a * s.q x : ℝ) : ℂ) * zi * star zj := by
    dsimp [bi, bj]
    have haa : a * star a = (Complex.normSq a : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj a
    calc (a * zi) * star (a * zj) * (s.q x : ℂ)
        = (a * star a) * (s.q x : ℂ) * zi * star zj := by rw [star_mul]; ring
      _ = ((Complex.normSq a * s.q x : ℝ) : ℂ) * zi * star zj := by
          rw [haa]; push_cast; ring
  have hgij : s'.g i j = s.g i.1 j.1 - a * zi * zj := by
    dsimp [s', S45.deleteState, a, c, d, zi, zj]
    rw [hsymxj]
    field_simp [hdne]
    ring
  rw [hsplit, hfull, hbibj, hdel, hsymxj, hgij]
  have hcomb : (s.g i.1 j.1).im - bi * (zj.im : ℂ) - star bj * (zi.im : ℂ) +
      ((Complex.normSq a * s.q x : ℝ) : ℂ) * zi * star zj -
      ((t * s.p x / Complex.normSq d : ℝ) : ℂ) * zi * star zj =
      (s.g i.1 j.1).im - a * zi * (zj.im : ℂ) - star a * star zj * (zi.im : ℂ) +
      ((-a.im : ℝ) : ℂ) * zi * star zj := by
    have hbj : star bj = star zj * star a := star_mul a zj
    rw [hbj, ← hcoeffBase]
    dsimp [bi]
    push_cast
    ring
  rw [hcomb]
  exact ward_polar_identity (s.g i.1 j.1) a zi zj

lemma submatrix_isUnit_and_inv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℂ) (hM : IsUnit M) :
    IsUnit (M.submatrix e e) ∧ (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hmul1 : (M.submatrix e e) * (M⁻¹.submatrix e e) = 1 := by
    rw [Matrix.submatrix_mul_equiv M M⁻¹ e e e, Matrix.mul_nonsing_inv M hdet,
      Matrix.submatrix_one_equiv]
  have hmul2 : (M⁻¹.submatrix e e) * (M.submatrix e e) = 1 := by
    rw [Matrix.submatrix_mul_equiv M⁻¹ M e e e, Matrix.nonsing_inv_mul M hdet,
      Matrix.submatrix_one_equiv]
  have hu : IsUnit (M.submatrix e e) :=
    ⟨⟨M.submatrix e e, M⁻¹.submatrix e e, hmul1, hmul2⟩, rfl⟩
  have hdetA : IsUnit (M.submatrix e e).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨hu, ?_⟩
  calc (M.submatrix e e)⁻¹
      = (M.submatrix e e)⁻¹ * ((M.submatrix e e) * (M⁻¹.submatrix e e)) := by rw [hmul1, mul_one]
    _ = ((M.submatrix e e)⁻¹ * (M.submatrix e e)) * (M⁻¹.submatrix e e) := by rw [Matrix.mul_assoc]
    _ = M⁻¹.submatrix e e := by rw [Matrix.nonsing_inv_mul _ hdetA, one_mul]

lemma reindex_one_sub_K {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (s : S45.State ι) (t : ℝ) :
    1 - (AgentS45.State.reindex e s).K t = (1 - s.K t).submatrix e e := by
  ext i j
  simp [AgentS45.State.reindex_K, Matrix.sub_apply, Matrix.one_apply]

lemma reindex_P {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (s : S45.State ι) (t : ℝ) (hunit : IsUnit (1 - s.K t)) :
    IsUnit (1 - (AgentS45.State.reindex e s).K t) ∧
      (AgentS45.State.reindex e s).P t = (s.P t).submatrix e e := by
  have hsub := submatrix_isUnit_and_inv e (1 - s.K t) hunit
  rw [← reindex_one_sub_K e s t] at hsub
  exact hsub

lemma reindex_lag {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (s : S45.State ι) (t : ℝ) (hunit : IsUnit (1 - s.K t)) (i : κ) :
    (AgentS45.State.reindex e s).lag t i = s.lag t (e i) := by
  obtain ⟨_, hP⟩ := reindex_P e s t hunit
  change ((AgentS45.State.reindex e s).P t *ᵥ (AgentS45.State.reindex e s).rawLag) i =
    (s.P t *ᵥ s.rawLag) (e i)
  rw [hP]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, S45.State.rawLag,
    AgentS45.State.reindex]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem F_diag_le_sqrt_of_row_cap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (s : S45.State ι) (i : ι)
    (hrow : s.fourthRow t Finset.univ i ≤ S45.rowCap t) :
    s.F t i i ≤ Real.sqrt t := by
  have hfour : ‖s.h t i i‖ ^ 4 ≤ S45.rowCap t :=
    (Finset.single_le_sum (fun j _ => pow_nonneg (norm_nonneg _) 4)
      (Finset.mem_univ i)).trans hrow
  have hcap : S45.rowCap t ≤ t := by
    calc S45.rowCap t = S45.power t (1 + S45.delta) := rfl
      _ ≤ S45.power t 1 :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num [S45.delta])
      _ = t := Real.rpow_one t
  have hsq : (s.F t i i) ^ 2 ≤ (Real.sqrt t) ^ 2 := by
    rw [Real.sq_sqrt ht.le]
    have hF : (s.F t i i) ^ 2 = ‖s.h t i i‖ ^ 4 := by
      simp only [S45.State.F, S45.entryAbsSquare]
      ring
    rw [hF]
    exact hfour.trans hcap
  have hF0 : 0 ≤ s.F t i i := by simp [S45.State.F, S45.entryAbsSquare]
  exact (sq_le_sq₀ hF0 (Real.sqrt_nonneg t)).mp hsq

/-- Small-scale threshold for cumulative Schur and `stepDen ≠ 0`. -/
theorem exists_schur_den_scale (C : ℝ) (hC : 1 ≤ C) :
    ∃ t0 > 0, t0 ≤ 1 ∧ ∀ t, 0 < t → t < t0 →
      S45.power t (S45.delta / 10) ≤ 1 / 4 ∧
      S45.power t S45.beta / (1 / C) ≤ 1 / 2 ∧
      2 * (1 + C ^ 2) * S45.power t S45.beta ≤ 1 / (2 * C) ∧
      C * Real.sqrt t < 1 / (2 * C) ∧
      Real.sqrt t < (4 * (3 * C) ^ 2)⁻¹ := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨t1, ht1, h1⟩ := AgentS45.power_small (e := S45.delta / 10)
    (by norm_num [S45.delta]) (a := 1 / 4) (by norm_num)
  obtain ⟨t2, ht2, h2⟩ := AgentS45.power_small (e := S45.beta)
    (by norm_num [S45.beta, S45.delta]) (a := 1 / (4 * C * (1 + C ^ 2))) (by positivity)
  obtain ⟨t3, ht3, h3⟩ := AgentS45.power_small (e := 1 / 2)
    (by norm_num) (a := 1 / (36 * C ^ 2)) (by positivity)
  let t0 := min 1 (min t1 (min t2 t3))
  have ht0pos : 0 < t0 := lt_min one_pos (lt_min ht1 (lt_min ht2 ht3))
  have ht0le : t0 ≤ 1 := min_le_left _ _
  refine ⟨t0, ht0pos, ht0le, fun t ht htt => ?_⟩
  have htt1 : t < t1 := lt_of_lt_of_le htt ((min_le_right _ _).trans (min_le_left _ _))
  have htt2 : t < t2 := lt_of_lt_of_le htt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htt3 : t < t3 := lt_of_lt_of_le htt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hp1 : S45.power t (S45.delta / 10) ≤ 1 / 4 := (h1 t ht htt1).le
  have hp2 := h2 t ht htt2
  have hp3 := h3 t ht htt3
  have hsqrt : Real.sqrt t = S45.power t (1 / 2) := Real.sqrt_eq_rpow t
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  refine ⟨hp1, ?_, ?_, ?_, ?_⟩
  · rw [div_div_eq_mul_div, div_one]
    have hle : C * S45.power t S45.beta ≤ C * (1 / (4 * C * (1 + C ^ 2))) :=
      mul_le_mul_of_nonneg_left hp2.le hCpos.le
    have heq : C * (1 / (4 * C * (1 + C ^ 2))) = 1 / (4 * (1 + C ^ 2)) := by
      field_simp
    have h4 : 1 / (4 * (1 + C ^ 2)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have hle : 2 * (1 + C ^ 2) * S45.power t S45.beta ≤
        2 * (1 + C ^ 2) * (1 / (4 * C * (1 + C ^ 2))) :=
      mul_le_mul_of_nonneg_left hp2.le (by positivity)
    have heq : 2 * (1 + C ^ 2) * (1 / (4 * C * (1 + C ^ 2))) = 1 / (2 * C) := by
      field_simp; ring
    linarith
  · rw [hsqrt]
    have hlt : C * S45.power t (1 / 2) < C * (1 / (36 * C ^ 2)) :=
      mul_lt_mul_of_pos_left hp3 hCpos
    have heq : C * (1 / (36 * C ^ 2)) = 1 / (36 * C) := by field_simp
    have h36 : 1 / (36 * C) ≤ 1 / (2 * C) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  · rw [hsqrt]
    have heq : (4 * (3 * C) ^ 2)⁻¹ = 1 / (36 * C ^ 2) := by ring
    rw [heq]
    exact hp3

end AndersonAC.AgentS45.NoReserve.Trace
