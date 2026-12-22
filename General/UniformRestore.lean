module

public import General.Finite

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Common thresholds for a class of site distributions. The finite estimate
uses the same support radius for every standardized law. Replacing the
recorded bounds leaves all coordinate laws and almost every operator
unchanged. -/
noncomputable section
namespace Anderson
open MeasureTheory Set Filter Topology OAI.Anderson AndersonAC
open scoped ENNReal

/-- Uniform version of the finite-volume assertion for standardized laws.
The threshold precedes the choice of law. -/
def UniformFive (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ R B : ℝ, 0 < R → 0 < B →
    ∃ c : ℝ, 0 < c ∧ ∀ P : Law, P.R = R → P.B ≤ B → P.mean = 0 → P.variance = 1 →
      ∀ g : ℝ, 0 < g → g < c →
        ∃ b : S9.CertificateBounds, ∀ E ∈ energyWindow d e₂,
          Tendsto (certificateProbability P d g E b) atTop (𝓝 1)

/-- The interval conclusion with one disorder threshold for the whole
class. The exceptional set can depend on the law and the coupling. -/
def CorollarySix (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ R B : ℝ, 0 < R → 0 < B →
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ P : Law, P.R ≤ R → P.B ≤ B →
      ∀ g : ℝ, 0 < g → g < g₀ → ∀ᵐ ω ∂P.iid d,
        Band (H P g ω) (leftEdge d e₂ + g * P.mean) (rightEdge d e₂ + g * P.mean)

namespace Law

/-- The variance lower bound fixes a common box for all standardized laws. -/
theorem standard_bounds (P : Law) {R B : ℝ} (hR : P.R ≤ R) (hB : P.B ≤ B) :
    P.standard.R ≤ 8 * Real.sqrt 2 * R * B ∧ P.standard.B ≤ R * B := by
  have hp := P.Bpos
  have hs := P.sigma_pos
  have hr := P.Rpos
  have hR' := hr.trans_le hR
  have hf : 1 ≤ 4 * Real.sqrt 2 * P.B * P.sigma := by
    apply (sq_le_sq₀ zero_le_one (by positivity : 0 ≤ 4 * Real.sqrt 2 * P.B * P.sigma)).mp
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), P.sigma_sq]
    have h := (div_le_iff₀' (by positivity : 0 < 32 * P.B ^ 2)).mp P.variance_lower
    linarith
  constructor
  · change 2 * P.R / P.sigma ≤ _
    rw [div_le_iff₀ hs]
    calc
      2 * P.R ≤ 2 * R := by linarith
      _ ≤ 2 * R * (4 * Real.sqrt 2 * P.B * P.sigma) :=
        le_mul_of_one_le_right (by positivity) hf
      _ = 8 * Real.sqrt 2 * R * P.B * P.sigma := by ring
      _ ≤ _ := by gcongr
  · change P.B * P.sigma ≤ _
    rw [mul_comm]
    exact mul_le_mul (P.sigma_le.trans hR) hB hp.le hR'.le

/-- An alternative pair of valid bounds for the same measure. -/
def withBounds (P : Law) {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hs : ∀ᵐ x ∂P.μ, |x| ≤ R) (hd : P.μ ≤ ENNReal.ofReal B • (volume : Measure ℝ)) :
    Law := ⟨P.μ, P.prob, R, hR, hs, B, hB, hd⟩

theorem band_of_withBounds (P : Law) {R B : ℝ} {hR : 0 < R} {hB : 0 < B}
    {hs : ∀ᵐ x ∂P.μ, |x| ≤ R} {hd : P.μ ≤ ENNReal.ofReal B • (volume : Measure ℝ)}
    {d : ℕ} {g a b : ℝ}
    (h : ∀ᵐ ω ∂P.iid d, Band (H (P.withBounds hR hB hs hd) g ω) a b) :
    ∀ᵐ ω ∂P.iid d, Band (H P g ω) a b := by
  let Q := P.withBounds hR hB hs hd
  have hQ : ∀ᵐ ω ∂P.iid d, H P g ω = H Q g ω := by
    have hh := H_ae_formula Q g d
    rw [show Q.iid d = P.iid d from rfl] at hh
    filter_upwards [H_ae_formula P g d, hh] with ω ho hn
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext x
    exact (ho u x).trans (hn u x).symm
  filter_upwards [h, hQ] with ω hω hEq
  rwa [hEq]

end Law

/-- The common standardized threshold is rescaled by the original support
radius. Spectral averaging is needed for each individual coupling only. -/
theorem corollary_six_of_uniformFive {e₂ : ℝ} (he : 0 < e₂) (h : UniformFive e₂) :
    CorollarySix e₂ := by
  intro d hd R B hR hB
  let L := 8 * Real.sqrt 2 * R * B
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨c,hc,hcert⟩ := h d hd L (R*B) hL (mul_pos hR hB)
  let laws := {P : Law | P.R ≤ R ∧ P.B ≤ B}
  have hstandard : ∀ P ∈ laws, ∀ s : ℝ, 0 < s → s < c →
      ∀ᵐ ω ∂P.standard.iid d, Band (H P.standard s ω) (leftEdge d e₂) (rightEdge d e₂) := by
    intro P hP s hs hsc
    obtain ⟨hr,hb⟩ := P.standard_bounds hP.1 hP.2
    let Q := P.standard.withBounds hL P.standard.Bpos
      (P.standard.support.mono fun _ hx => hx.trans hr) P.standard.density
    obtain ⟨b,hb'⟩ := hcert Q rfl hb P.standard_mean P.standard_variance s hs hsc
    have hhalf : HalfCertificates Q d s (energyWindow d e₂) := by
      let _ : SiteLaw := Q.boxed
      refine ⟨b, height s, height_comparable hs, fun E hE => ?_⟩
      filter_upwards [(hb' E hE).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
        with m hm
      have hr' : (1:ℝ)/2 < certificateProbability Q d s E b m := hm
      have hx := ENNReal.ofReal_le_ofReal hr'.le
      unfold certificateProbability Measure.real at hx
      simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hx
    rw [window_eq] at hhalf
    have hI := edges_ordered d he 0
    simp only [add_zero] at hI
    exact P.standard.band_of_withBounds (band_of_halfCertificates Q d hd s hs hI hhalf)
  obtain ⟨hpos, hband⟩ := uniform_threshold hR hc laws (fun _ hP => hP.1) hstandard
  exact ⟨c/R, hpos, fun P hr hb => hband P ⟨hr,hb⟩⟩

/-- Equivalent use of the class bounds directly on the measure, even
when the law was originally supplied with looser numerical bounds. -/
theorem CorollarySix.of_bounds {e₂ : ℝ} (h : CorollarySix e₂) (d : ℕ) (hd : 3 ≤ d)
    (R B : ℝ) (hR : 0 < R) (hB : 0 < B) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ P : Law, (∀ᵐ x ∂P.μ, |x| ≤ R) →
      P.μ ≤ ENNReal.ofReal B • (volume : Measure ℝ) →
      ∀ g : ℝ, 0 < g → g < g₀ → ∀ᵐ ω ∂P.iid d,
        Band (H P g ω) (leftEdge d e₂ + g * P.mean) (rightEdge d e₂ + g * P.mean) := by
  obtain ⟨g₀,h₀,hband⟩ := h d hd R B hR hB
  refine ⟨g₀,h₀,?_⟩
  intro P hs hdom g hg hsmall
  let Q := P.withBounds hR hB hs hdom
  exact P.band_of_withBounds (hband Q le_rfl le_rfl g hg hsmall)

end Anderson
