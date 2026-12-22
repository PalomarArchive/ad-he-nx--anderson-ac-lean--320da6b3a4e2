module

public import General.ClosedEnergy
public import General.IncrementMeas

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The numerical stopping screen in the first sweep is measurable in
the observed matrix. Its diagonal background and comparison forms are
fixed on each choice of surviving set. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory S45 Matrix Set
open scoped Matrix.Norms.L2Operator

variable {α ι : Type} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]

theorem formula_const (p : Prop) : MeasurableSet {a : α | p} := by
  by_cases hp : p <;> simp [hp]

theorem matrix_symmetric {𝕜 : Type} [MeasurableSpace 𝕜] [MeasurableEq (Matrix ι ι 𝕜)]
    {M : α → Matrix ι ι 𝕜} (h : Measurable M) :
    MeasurableSet {a | (M a).IsSymm} := by
  refine measurableSet_eq_fun (f := fun a => (M a)ᵀ) (g := M) ?_ h
  exact Measurable.of_eval_matrix _ fun i j => h.eval_matrix

theorem StateMeas.ward_test {s : α → State ι} (hs : StateMeas s) (t : ℝ) :
    MeasurableSet {a | (s a).ward t} := by
  have hh : Measurable fun a => (s a).h t :=
    Measurable.of_eval_matrix _ fun i j => hs.h_entry t i j
  have hd : Measurable fun a => Matrix.diagonal (fun i => ((s a).p i : ℂ)) := by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [diagonal_apply]
    by_cases h : i = j
    · simp only [if_pos h]
      exact Complex.measurable_ofReal.comp (hs.p_entry _)
    · simp only [if_neg h]
      exact measurable_const
  have hi : Measurable fun a => matrixIm (s a).g :=
    Measurable.of_eval_matrix _ fun i j => Complex.measurable_ofReal.comp
      (Complex.measurable_im.comp (hs.g_entry i j))
  have ht : Measurable fun a => ((s a).h t)ᴴ := by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    exact continuous_star.measurable.comp (hs.h_entry t j i)
  exact measurableSet_eq_fun ((hh.mul hd).mul ht) hi

theorem StateMeas.row_norm {s : α → State ι} (hs : StateMeas s) (t : ℝ) :
    Measurable fun a => rowNorm ((s a).P t) := by
  unfold rowNorm
  refine Measurable.norm (Measurable.of_eval fun i => ?_)
  exact Finset.measurable_sum _ fun j _ => (hs.P t).eval_matrix.norm

def chargeLimit (t C : ℝ) (Λ : Form ι) (r : ι → ℂ) : Form ι :=
  fun y => (1 + C * power t kappa) * (∑ i, y i ^ 2 / (r i).im ^ 2) + C * t * Λ y

theorem numeric_iff (s : State ι) (t C : ℝ) (Λ V : Form ι) :
    Prestate t C Λ V s ↔
      (0 < t ∧ t < 1 ∧ (∀ i, ‖s.r i‖ ≤ C ∧ 1 / C ≤ s.p i ∧ s.p i ≤ C) ∧
        (∀ y, neutral y → Λ y ≤ C * power (l1 y) (4 / 3) * power (l2sq y) (1 / 3)) ∧
        (∀ y, neutral y → V y ≤ l2sq y + C * t * power (l1 y) (4 / 3) * power (l2sq y) (1 / 3)) ∧
        1 / (Fintype.card ι : ℝ) ≤ C * power t (1 + delta + kappa)) ∧
      s.g.IsSymm ∧ s.ward t ∧ ‖s.K t‖ ≤ 1 / 2 ∧
      energyTests (chargeLimit t C Λ s.r) (s.D t) ∧
      (∀ i, s.fourthRow t Finset.univ i ≤ rowCap t) ∧
      ∀ i, ‖s.lag t i‖ ≤ power t beta := by
  rw [energyTests_iff]
  constructor
  · intro h
    exact ⟨⟨h.scale.1,h.scale.2,h.broad,h.fourier,h.dual_fourier,h.volume⟩,
      h.symmetric,h.ward,h.K_cap,⟨h.kernel,h.sharp⟩,h.row_cap,h.lag_cap⟩
  · rintro ⟨⟨h1,h2,hb,hf,hd,hv⟩,hs,hw,hk,⟨he,hq⟩,hr,hl⟩
    exact ⟨⟨h1,h2⟩,hb,hs,hw,hk,isUnit_one_sub_of_norm_lt_one (hk.trans_lt (by norm_num)),
      he,hr,hl,hq,hf,hd,hv⟩

theorem StateMeas.prestate {s : α → State ι} (hs : StateMeas s) (t C : ℝ)
    (Λ V : Form ι) {r : ι → ℂ} (hr : ∀ a, (s a).r = r) :
    MeasurableSet {a | Prestate t C Λ V (s a)} := by
  have hrow : MeasurableSet {a | ∀ i, (s a).fourthRow t Finset.univ i ≤ rowCap t} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hs.fourthRow t _ i) measurable_const
  have hlag : MeasurableSet {a | ∀ i, ‖(s a).lag t i‖ ≤ power t beta} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hs.lag_entry t i).norm measurable_const
  simp only [numeric_iff,State.p,hr]
  refine MeasurableSet.inter (formula_const _) ((matrix_symmetric hs.g).inter
    ((hs.ward_test t).inter ((measurableSet_le (hs.K t).norm measurable_const).inter
    (((energy_closed _).measurableSet.preimage (hs.D t)).inter ?_))))
  exact hrow.inter hlag

end AndersonAC.Monitor
