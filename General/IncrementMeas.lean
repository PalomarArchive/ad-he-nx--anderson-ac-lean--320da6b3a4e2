module

public import AndersonAC.S45.Definitions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/- Portions adapted from Yao Xu, anderson-ac-lean4, Apache 2.0.
   The numerical monitor estimates apply to variable moments and no binary sampler. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem measurable_matrix_inv {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable (fun A : Matrix n n ℂ => A⁻¹) := by
  have h : (fun A : Matrix n n ℂ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).smul
    (continuous_id.matrix_adjugate).measurable

section StateMeas
variable {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A measurable family of `S45` states. -/
structure StateMeas (s : α → S45.State ι) : Prop where
  g : Measurable fun a => (s a).g
  r : Measurable fun a => (s a).r

variable {s : α → S45.State ι}

theorem StateMeas.g_entry (hs : StateMeas s) (i j : ι) : Measurable fun a => (s a).g i j :=
  hs.g.eval_matrix

theorem StateMeas.r_entry (hs : StateMeas s) (i : ι) : Measurable fun a => (s a).r i :=
  (measurable_pi_apply i).comp hs.r

theorem StateMeas.h_entry (hs : StateMeas s) (t : ℝ) (i j : ι) :
    Measurable fun a => (s a).h t i j := by
  simp only [S45.State.h, Matrix.smul_apply, smul_eq_mul]
  exact (hs.g_entry i j).const_mul _

theorem StateMeas.K_entry (hs : StateMeas s) (t : ℝ) (i j : ι) :
    Measurable fun a => (s a).K t i j := by
  simp only [S45.State.K, S45.entrywiseSquare, AndersonAC.Blueprint.entrywiseSquare]
  exact (hs.h_entry t i j).pow_const 2

theorem StateMeas.F_entry (hs : StateMeas s) (t : ℝ) (i j : ι) :
    Measurable fun a => (s a).F t i j := by
  simp only [S45.State.F, S45.entryAbsSquare]
  exact (continuous_norm.measurable.comp (hs.h_entry t i j)).pow_const 2

theorem StateMeas.p_entry (hs : StateMeas s) (i : ι) : Measurable fun a => (s a).p i :=
  Complex.measurable_im.comp (hs.r_entry i)

theorem StateMeas.q_entry (hs : StateMeas s) (i : ι) : Measurable fun a => (s a).q i :=
  Complex.measurable_im.comp (hs.g_entry i i)

theorem StateMeas.K (hs : StateMeas s) (t : ℝ) : Measurable fun a => (s a).K t :=
  Measurable.of_eval_matrix _ fun i j => hs.K_entry t i j

theorem StateMeas.P (hs : StateMeas s) (t : ℝ) : Measurable fun a => (s a).P t := by
  simp only [S45.State.P]
  refine measurable_matrix_inv.comp ?_
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.sub_apply]
  exact measurable_const.sub (hs.K_entry t i j)

theorem StateMeas.lag_entry (hs : StateMeas s) (t : ℝ) (i : ι) :
    Measurable fun a => (s a).lag t i := by
  simp only [S45.State.lag, Matrix.mulVec, dotProduct, S45.State.rawLag]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (hs.P t).eval_matrix.mul ((hs.g_entry j j).sub (hs.r_entry j))

theorem StateMeas.fourthRow (hs : StateMeas s) (t : ℝ) (C : Finset ι) (i : ι) :
    Measurable fun a => (s a).fourthRow t C i := by
  simp only [S45.State.fourthRow]
  exact Finset.measurable_sum _ fun j _ =>
    (continuous_norm.measurable.comp (hs.h_entry t i j)).pow_const 4

theorem StateMeas.D (hs : StateMeas s) (t : ℝ) : Measurable fun a => (s a).D t := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [S45.State.D, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mul_apply]
  refine Measurable.sub ?_ ?_
  · by_cases hij : i = j
    · simp only [hij, if_true]; exact (hs.p_entry j).mul (hs.q_entry j)
    · simp only [hij, if_false]; exact measurable_const
  · refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
    · refine Finset.measurable_sum _ fun l _ => Measurable.mul ?_ (hs.F_entry t l k)
      by_cases hil : i = l
      · simp only [hil, if_true]; exact hs.p_entry l
      · simp only [hil, if_false]; exact measurable_const
    · by_cases hkj : k = j
      · simp only [hkj, if_true]; exact hs.p_entry j
      · simp only [hkj, if_false]; exact measurable_const

theorem StateMeas.gamma (hs : StateMeas s) (t : ℝ) (x : ι) {ξ : α → ℝ} (hξ : Measurable ξ) :
    Measurable fun a => S45.gamma t (s a) x (ξ a) := by
  simp only [S45.gamma]
  have hξc : Measurable fun a => ((ξ a : ℝ) : ℂ) := Complex.measurable_ofReal.comp hξ
  have hnum : Measurable fun a => ((ξ a : ℝ) : ℂ) + (t : ℂ) * (s a).r x :=
    hξc.add ((hs.r_entry x).const_mul _)
  exact hnum.div (measurable_const.mul (measurable_const.add (hnum.mul (hs.g_entry x x))))

theorem S45_pad_apply {ι' : Type*} [DecidableEq ι'] {β : Type*} [Zero β] (S : Finset ι')
    (A : Matrix S S β) (i j : ι') :
    S45.pad S A i j = if h : i ∈ S ∧ j ∈ S then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := by
  unfold S45.pad
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

theorem Jinc_apply (t : ℝ) (s : S45.State ι) (x : ι) (ξ : ℝ) (i j : ι) :
    S45.Jinc t s x ξ i j = if hi : i ∈ S45.survivors x then if hj : j ∈ S45.survivors x then
      (-2 * S45.gamma t s x ξ * s.h t i x * s.h t i j * s.h t x j +
        ((S45.gamma t s x ξ) ^ 2 - (1 - s.K t x x)⁻¹) * s.K t i x * s.K t x j) else 0 else 0 :=
  rfl

theorem StateMeas.Jinc (hs : StateMeas s) (t : ℝ) (x : ι) {ξ : α → ℝ} (hξ : Measurable ξ) :
    Measurable fun a => S45.Jinc t (s a) x (ξ a) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Jinc_apply]
  by_cases h : i ∈ S45.survivors x ∧ j ∈ S45.survivors x
  · simp only [dif_pos h.1, dif_pos h.2]
    have hg := hs.gamma t x hξ
    refine Measurable.add ?_ ?_
    · exact (((measurable_const.mul hg).mul (hs.h_entry t i x)).mul
        (hs.h_entry t i j)).mul (hs.h_entry t x j)
    · exact (((hg.pow_const 2).sub (measurable_const.sub (hs.K_entry t x x)).inv).mul
        (hs.K_entry t i x)).mul (hs.K_entry t x j)
  · by_cases hi : i ∈ S45.survivors x
    · have hj : j ∉ S45.survivors x := fun hj => h ⟨hi, hj⟩
      simp only [dif_pos hi, dif_neg hj]; exact measurable_const
    · simp only [dif_neg hi]; exact measurable_const

theorem Linc_apply (t : ℝ) (s : S45.State ι) (x : ι) (ξ : ℝ) (i j : ι) :
    S45.Linc t s x ξ i j = if hi : i ∈ S45.survivors x then if hj : j ∈ S45.survivors x then
      S45.laplacian (S45.Ledge t s x ξ) ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 :=
  rfl

theorem StateMeas.Linc (hs : StateMeas s) (t : ℝ) (x : ι) {ξ : α → ℝ} (hξ : Measurable ξ) :
    Measurable fun a => S45.Linc t (s a) x (ξ a) := by
  have hE : ∀ i j : S45.survivors x, Measurable fun a => S45.Ledge t (s a) x (ξ a) i j := by
    intro i j
    simp only [S45.Ledge]
    have hg := hs.gamma t x hξ
    refine ((hs.p_entry i).mul (hs.p_entry j)).mul (Measurable.add ?_ ?_)
    · refine measurable_const.mul (Complex.measurable_re.comp ?_)
      exact ((hg.mul (continuous_star.measurable.comp (hs.h_entry t i j))).mul
        (hs.h_entry t i x)).mul (hs.h_entry t x j)
    · refine ((Measurable.sub ?_ ?_).mul (hs.F_entry t i x)).mul (hs.F_entry t x j)
      · exact (continuous_norm.measurable.comp hg).pow_const 2
      · exact (hs.p_entry x).div ((hs.q_entry x).sub ((hs.p_entry x).mul (hs.F_entry t x x)))
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Linc_apply]
  by_cases h : i ∈ S45.survivors x ∧ j ∈ S45.survivors x
  · simp only [dif_pos h.1, dif_pos h.2]
    unfold S45.laplacian
    by_cases hij : (⟨i, h.1⟩ : S45.survivors x) = ⟨j, h.2⟩
    · simp only [if_pos hij]
      exact Finset.measurable_sum _ fun k _ => by
        by_cases hk : k = ⟨i, h.1⟩
        · simp only [if_pos hk]; exact measurable_const
        · simp only [if_neg hk]; exact hE _ _
    · simp only [if_neg hij]; exact (hE _ _).neg
  · by_cases hi : i ∈ S45.survivors x
    · have hj : j ∉ S45.survivors x := fun hj => h ⟨hi, hj⟩
      simp only [dif_pos hi, dif_neg hj]; exact measurable_const
    · simp only [dif_neg hi]; exact measurable_const

end StateMeas
section IncMeas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem constStateMeas_a2 (s : S45.State ι) : StateMeas (fun _ : ℝ => s) :=
  ⟨measurable_const, measurable_const⟩

theorem measurable_Jinc_a2 (t : ℝ) (s : S45.State ι) (x : ι) :
    Measurable fun z : ℝ => S45.Jinc t s x z :=
  (constStateMeas_a2 s).Jinc t x measurable_id

theorem measurable_Linc_a2 (t : ℝ) (s : S45.State ι) (x : ι) :
    Measurable fun z : ℝ => S45.Linc t s x z :=
  (constStateMeas_a2 s).Linc t x measurable_id

theorem measurable_pullback_Linc_a2 {H : Type*} [Fintype H] (t : ℝ) (s : S45.State ι) (x : ι)
    (B : Matrix ι H ℝ) : Measurable fun z : ℝ => S45.pullback B (S45.Linc t s x z) := by
  have hL := measurable_Linc_a2 t s x
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [S45.pullback, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum _ fun l _ => Measurable.mul_const ?_ _
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul hL.eval_matrix

theorem measurable_lagInc_a2 (t : ℝ) (s : S45.State ι) (x w : ι) :
    Measurable fun z : ℝ => S45.lagInc t s x z w := by
  unfold S45.lagInc
  by_cases hw : w ∈ S45.survivors x
  · simp only [dif_pos hw]
    have hc : Measurable fun z : ℝ => ((z : ℂ) + t * s.r x) :=
      (Complex.measurable_ofReal.comp measurable_id).add measurable_const
    have hs : StateMeas (fun z : ℝ => S45.deleteState t s x z) := by
      refine ⟨Measurable.of_eval_matrix _ fun i j => ?_, measurable_const⟩
      simp only [S45.deleteState]
      exact measurable_const.sub (((hc.mul measurable_const).mul measurable_const).div
        (measurable_const.add (hc.mul measurable_const)))
    exact (hs.lag_entry t ⟨w, hw⟩).sub measurable_const
  · simp only [dif_neg hw]
    exact measurable_const

theorem measurable_fourthProxy_a2 (t : ℝ) (s : S45.State ι) (cols : Finset ι) (w x : ι) :
    Measurable fun z : ℝ => S45.fourthProxy t s cols w x z := by
  unfold S45.fourthProxy
  by_cases h : w = x
  · simp only [if_pos h]
    exact measurable_const
  · simp only [if_neg h]
    have hg : Measurable fun z : ℝ => S45.gamma t s x z :=
      (constStateMeas_a2 s).gamma t x measurable_id
    refine Finset.measurable_sum _ fun j _ => Measurable.sub ?_ measurable_const
    exact (continuous_norm.measurable.comp
      (measurable_const.sub ((hg.mul measurable_const).mul measurable_const))).pow_const 4

end IncMeas

end AndersonAC.Monitor
