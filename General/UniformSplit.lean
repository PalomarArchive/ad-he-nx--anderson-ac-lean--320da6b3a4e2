module

public import General.UniformGram
public import General.Tagged

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A common increment bound for Lemma 2. A single pruning rate and a
single bound on the width of the initial interval suffice. Both output
laws retain the given support radius. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Pruning Moments Posterior Seeds
open scoped ENNReal

/-- Use the prescribed pruning index in the weighted restriction of
`Moments.component`, retaining its explicit lower mass bound. -/
private theorem component_at (P : Law) {t : ℝ} {n : ℕ} (ht : 0 < t)
    (hinv : IsUnit (gram (surviving P n)).det)
    (hb : ∀ x ∈ kept P n, t/2 ≤ t + quad (coefficients P t n) x ∧
        t + quad (coefficients P t n) x ≤ 1) :
    ∃ Q : Portion P t, RegularTree Q.law (root P) (rate n / 2) := by
  let S := kept P n
  let w : ℝ → ℝ := fun x => t + quad (coefficients P t n) x
  let f : ℝ → ℝ≥0∞ := S.indicator (fun x => ENNReal.ofReal (w x))
  let ν := P.μ.withDensity f
  have hS : MeasurableSet S := kept_meas P n
  have hw : Continuous w := continuous_const.add (quad_cont _)
  have hf : Measurable f := hw.measurable.ennreal_ofReal.indicator hS
  have hupper : ν ≤ P.μ.restrict S := by
    rw [← withDensity_indicator_one hS]
    apply withDensity_mono
    apply ae_of_all
    intro x
    by_cases hx : x ∈ S
    · simp only [f, indicator_of_mem hx, Pi.one_apply]
      exact ENNReal.ofReal_le_one.mpr (hb x hx).2
    · simp only [f, indicator_of_notMem hx, le_refl]
  have hlower : ENNReal.ofReal (t/2) • P.μ.restrict S ≤ ν := by
    rw [← withDensity_const, ← withDensity_indicator hS]
    apply withDensity_mono
    apply ae_of_all
    intro x
    by_cases hx : x ∈ S
    · simp only [f, indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (hb x hx).1
    · simp only [f, indicator_of_notMem hx, le_refl]
  have hraw (i : Fin 3) : raw ν i = t * raw P.μ i := by
    have hft : ∀ᵐ x ∂P.μ, f x < ∞ := by
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ S
      · simp only [f, indicator_of_mem hx, ENNReal.ofReal_lt_top]
      · simp [f,hx]
    change (∫ x, feature i x ∂P.μ.withDensity f) = _
    rw [integral_withDensity_eq_integral_toReal_smul hf hft,
      ← weighted_integral P hinv i, ← integral_indicator hS]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ S
    · have hp : 0 ≤ w x := (half_pos ht).le.trans (hb x hx).1
      simp only [f, indicator_of_mem hx, ENNReal.toReal_ofReal hp, smul_eq_mul]
      exact mul_comm _ _
    · change (f x).toReal • feature i x = S.indicator _ x
      simp [f,hx]
  let Q : Portion P t := ⟨ν, ht, hupper.trans Measure.restrict_le_self, hraw⟩
  refine ⟨Q, half_pos (rate_pos n), ?_, ?_⟩
  · have he : ∀ᵐ x ∂P.μ, x ∈ (root P).region := by
      filter_upwards [P.ae_box] with x hx
      exact ⟨show -(P.R+1) < x by linarith [hx.1], show x ≤ P.R+1 by linarith [hx.2]⟩
    exact he.filter_mono ((Measure.absolutelyContinuous_of_le Q.le).smul_left _).ae_le
  intro j J hJ hpos
  have hq : Q.law.μ.real J.region = t⁻¹ * ν.real J.region := by
    change (ENNReal.ofReal t⁻¹ • ν).real _ = _
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
  rw [hq] at hpos ⊢
  have htν : ν J.region ≠ ∞ := ((Q.le _).trans_lt (measure_lt_top _ _)).ne
  have hu := ENNReal.toReal_mono (measure_ne_top (P.μ.restrict S) _) (hupper J.region)
  change ν.real J.region ≤ (P.μ.restrict S).real J.region at hu
  rw [measureReal_restrict_apply J.meas, inter_comm] at hu
  have hv : 0 < ν.real J.region := pos_of_mul_pos_right hpos (inv_pos.mpr ht).le
  have hocc := occupied P.μ (rate n) hJ (hv.trans_le hu)
  have hl := ENNReal.toReal_mono htν (hlower J.region)
  change (ENNReal.ofReal (t/2) • P.μ.restrict S).real J.region ≤ ν.real J.region at hl
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (half_pos ht).le,
    measureReal_restrict_apply J.meas, inter_comm] at hl
  apply (le_inv_mul_iff₀ ht).mpr
  calc
    _ = t/2 * floorMass (rate n) j J := by unfold floorMass; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hocc (half_pos ht).le).trans hl

/-- The diameter estimate with a specified density bound and root width. -/
private theorem common_diameter {P : Law} {I : Cell} {a D : ℝ} {k : ℕ}
    (reg : RegularTree P I a) (hD : P.B ≤ D) (hw : I.width ≤ (2:ℝ)^k) :
    UniformDiameter P I (12*D/a*((k:ℝ)+2)^2) := by
  intro n s
  have hj : (s.j:ℝ) ≤ n + (k:ℝ) := by
    exact_mod_cast depth_le s.enclosed s.desc s.var k hw
  have hx : (s.j:ℝ)+1+1 ≤ ((k:ℝ)+2)*((n:ℝ)+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  refine (width_at_depth s.enclosed reg s.desc s.var).trans ?_
  unfold Posterior.envelope
  rw [mul_assoc (12*D/a) (((k:ℝ)+2)^2) (((n:ℝ)+1)^2), ← mul_pow]
  have := reg.pos
  have := P.Bpos.trans_le hD
  gcongr

/-- Construct the realization with the prescribed bound rather than
selecting a new constant for each law. -/
private def realization_of_diameter {ρ : Law} {I : Cell} {a C : ℝ}
    (hm : ρ.mean = 0) (hv : ρ.variance = 1) (reg : RegularTree ρ I a)
    (hd : UniformDiameter ρ I C) : Realization ρ C :=
  let s := Node.start reg hv
  { X := Walk.value s hd
    M := Walk.M s
    posterior := fun n u => (Walk.path s n u).law.μ
    sample := Walk.preserves s hd
    adapted := Walk.M_adapted s
    mean := Walk.conditional_mean s hd
    zero := fun _ => hm
    variance := fun n => by simpa only [target_eq] using Walk.conditional_variance s hd n
    centered := Walk.increment_mean s
    second := fun n => by simpa only [target_eq, Walk.D] using Walk.increment_second s hd n
    jump := Walk.jump s hd
    tail := Walk.residual_bound s hd
    probability := fun _ _ => inferInstance
    finite := Walk.finite_laws s
    measurable := fun n B => Walk.observable s n (fun r => r.law.μ.real B)
    law := Walk.conditional_law s hd }

/-- A common pruning index gives a common bound for both the steps
and the unrevealed part of the martingale. -/
theorem uniform_split (R B p : ℝ) (hR : 0 < R) (hB : 0 < B) (hp : 0 < p) (hp' : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Law, P.R ≤ R → P.B ≤ B → P.mean = 0 → P.variance = 1 →
      ∃ W : Split P p, W.C = C ∧ W.τ.R = P.R := by
  have ht := sub_pos.mpr hp'
  have ht' : 1 - p < 1 := sub_lt_self _ hp
  obtain ⟨n,hn⟩ := uniform_weight_bounds R B (1-p) hR hB ht ht'
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2 * (R+1)) (by norm_num : (1:ℝ) < 2)
  let D := (1-p)⁻¹ * B
  let C := 12*D/(rate n/2)*((k:ℝ)+2)^2
  have hC : 0 < C := by
    have := rate_pos n
    unfold C D
    positivity
  refine ⟨C,hC,?_⟩
  intro P hPR hPB hm hv
  obtain ⟨hinv,hweight⟩ := hn P hPR hPB
  obtain ⟨Q,hQ⟩ := component_at P ht hinv hweight
  have hD : Q.law.B ≤ D := mul_le_mul_of_nonneg_left hPB (inv_nonneg.mpr ht.le)
  have hwidth : (root P).width ≤ (2:ℝ)^k := by
    change P.R + 1 - -(P.R + 1) ≤ _
    linarith
  have hd : UniformDiameter Q.law (root P) C := common_diameter hQ hD hwidth
  have hρ := Q.mean.trans hm
  have vρ := Q.variance.trans hv
  refine ⟨⟨hp,hp',Q.law,(Q.rest ht').law,C,hC,?_,hρ,(Q.rest ht').mean.trans hm,
    vρ,(Q.rest ht').variance.trans hv,realization_of_diameter hρ vρ hQ hd⟩,rfl,rfl⟩
  simpa only [sub_sub_cancel] using Q.decompose ht'

end Anderson
