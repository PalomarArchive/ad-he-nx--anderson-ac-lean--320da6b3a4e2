module

public import General.Screen

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The split sweep uses the newly solved diagonal at the beginning of each
stage. Its value need not be constant as the revealed disorder varies.
The charge test remains Borel after adjoining an extra real coordinate
per site, equal to the inverse square of the imaginary part.
-/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory S45 Matrix Set
open scoped Matrix.Norms.L2Operator

variable {α ι : Type} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]

def weightedLimit (t C : ℝ) (Λ : Form ι) (w : ι → ℝ) : Form ι :=
  fun y => (1 + C * power t kappa) * (∑ i, y i ^ 2 * w i) + C * t * Λ y

theorem weighted_closed (t C : ℝ) (Λ : Form ι) :
    IsClosed {u : RMat ι × (ι → ℝ) | energyTests (weightedLimit t C Λ u.2) u.1} := by
  simp only [energyTests,Matrix.IsSymm,ofPred_and,ofPred_forall]
  refine (isClosed_eq continuous_fst.matrix_transpose continuous_fst).inter
    ((isClosed_iInter fun f => isClosed_le continuous_const ((continuous_form f).comp continuous_fst)).inter
    ((isClosed_iInter fun c => isClosed_eq ((continuous_form _).comp continuous_fst) continuous_const).inter ?_))
  refine isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun f =>
    isClosed_le (continuous_const.sub ((continuous_form f).comp continuous_fst)) ?_
  unfold weightedLimit
  fun_prop

theorem StateMeas.energy_variable {s : α → State ι} (hs : StateMeas s) (t C : ℝ)
    (Λ : Form ι) :
    MeasurableSet {a | energyTests (chargeLimit t C Λ (s a).r) ((s a).D t)} := by
  have hw : Measurable (fun a i => ((s a).p i ^ 2)⁻¹) :=
    Measurable.of_eval fun i => ((hs.p_entry i).pow_const 2).inv
  have h := (weighted_closed t C Λ).measurableSet.preimage ((hs.D t).prodMk hw)
  have he (a : α) : weightedLimit t C Λ (fun i => ((s a).p i ^ 2)⁻¹) =
      chargeLimit t C Λ (s a).r := by
    funext y
    simp only [weightedLimit,State.p,chargeLimit,div_eq_mul_inv]
  simpa only [Set.preimage_ofPred_eq,he] using h

theorem StateMeas.prestate_variable {s : α → State ι} (hs : StateMeas s) (t C : ℝ)
    (Λ V : Form ι) : MeasurableSet {a | Prestate t C Λ V (s a)} := by
  have hrow : MeasurableSet {a | ∀ i, (s a).fourthRow t Finset.univ i ≤ rowCap t} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hs.fourthRow t _ i) measurable_const
  have hlag : MeasurableSet {a | ∀ i, ‖(s a).lag t i‖ ≤ power t beta} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hs.lag_entry t i).norm measurable_const
  have hb : MeasurableSet {a | ∀ i, ‖(s a).r i‖ ≤ C ∧ 1 / C ≤ (s a).p i ∧ (s a).p i ≤ C} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_le (hs.r_entry i).norm measurable_const).inter
      ((measurableSet_le measurable_const (hs.p_entry i)).inter
        (measurableSet_le (hs.p_entry i) measurable_const))
  simp only [numeric_iff]
  refine MeasurableSet.inter ((formula_const _).inter ((formula_const _).inter
    (hb.inter (formula_const _)))) ((matrix_symmetric hs.g).inter
    ((hs.ward_test t).inter ((measurableSet_le (hs.K t).norm measurable_const).inter
      ((hs.energy_variable t C Λ).inter ?_))))
  exact hrow.inter hlag

theorem Screen.test_variable {P : Type} [Fintype P] [DecidableEq P]
    {D : ℕ} {kind : MonitorKind} {L : Finset P}
    (M : Screen L D kind) (t C : ℝ) (Λ V : Form L)
    {s : α → State L} (hs : StateMeas s) :
    MeasurableSet {a | M.test t C Λ V (s a)} :=
  (hs.prestate_variable t C Λ V).inter
    ((measurableSet_le (hs.row_norm t) measurable_const).inter
      (((form_upper_closed C M.A).measurableSet.preimage (hs.D t)).inter (formula_const _)))

end AndersonAC.Monitor
