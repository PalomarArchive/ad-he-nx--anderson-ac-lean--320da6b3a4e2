module

public import General.Channel

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Measurability jointly in the visible state and the new scalar sample.
The entries of the state may themselves depend on the entire visible past. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory S45 Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {α ι : Type} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
variable {s : α → State ι} {ξ : α → ℝ}

theorem StateMeas.deleted (hs : StateMeas s) (t : ℝ) (x : ι) (hξ : Measurable ξ) :
    StateMeas (fun a => deleteState t (s a) x (ξ a)) := by
  have hc : Measurable (fun a => ((ξ a : ℂ) + t * (s a).r x)) :=
    (Complex.measurable_ofReal.comp hξ).add (measurable_const.mul (hs.r_entry x))
  refine ⟨Measurable.of_eval_matrix _ fun i j => ?_,Measurable.of_eval fun i => hs.r_entry i.val⟩
  exact (hs.g_entry i j).sub (((hc.mul (hs.g_entry i x)).mul (hs.g_entry x j)).div
    (measurable_const.add (hc.mul (hs.g_entry x x))))

theorem StateMeas.lag_change (hs : StateMeas s) (t : ℝ) (x w : ι) (hξ : Measurable ξ) :
    Measurable fun a => lagInc t (s a) x (ξ a) w := by
  unfold lagInc
  by_cases hw : w ∈ survivors x
  · simp only [dif_pos hw]
    exact ((hs.deleted t x hξ).lag_entry t ⟨w,hw⟩).sub (hs.lag_entry t w)
  · simp only [dif_neg hw]
    exact measurable_const

theorem StateMeas.row_change (hs : StateMeas s) (t : ℝ) (cols : Finset ι) (x w : ι)
    (hξ : Measurable ξ) : Measurable fun a => fourthProxy t (s a) cols w x (ξ a) := by
  unfold fourthProxy
  by_cases h : w = x
  · simp only [if_pos h]
    exact measurable_const
  · simp only [if_neg h]
    have hg := hs.gamma t x hξ
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (((hs.h_entry t w j).sub ((hg.mul (hs.h_entry t w x)).mul
      (hs.h_entry t x j))).norm.pow_const 4).sub ((hs.h_entry t w j).norm.pow_const 4)

variable {H : Type} [Fintype H] [DecidableEq H]

theorem StateMeas.pull_change (hs : StateMeas s) (t : ℝ) (x : ι) (B : Matrix ι H ℝ)
    (hξ : Measurable ξ) : Measurable fun a => pullback B (S45.Linc t (s a) x (ξ a)) := by
  have hL := hs.Linc t x hξ
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [pullback, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum _ fun l _ => Measurable.mul_const ?_ _
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul hL.eval_matrix

variable {D : ℕ} {kind : MonitorKind} {L : Finset ι}

theorem Channel.measurable (q : Channel L H D kind) {s : α → State L} (hs : StateMeas s)
    (t : ℝ) (cols : Finset L) (B : Matrix L H ℝ) (x : L) (hξ : Measurable ξ) :
    Measurable fun a => q.read t (s a) cols B x (ξ a) := by
  cases q with
  | kernel I e => exact (ΦJ_a2 I e L).continuous.measurable.comp (hs.Jinc t x hξ)
  | laplace e => exact (ΦL_a2 e).continuous.measurable.comp (hs.pull_change t x B hξ)
  | lag w e => exact (ΦS_a2 D e).continuous.measurable.comp (hs.lag_change t x w hξ)
  | row w e =>
    exact (ΦR_a2 D e).continuous.measurable.comp
      ((hs.row_change t cols x w hξ).div_const _)
  | silent _ => exact measurable_const

end AndersonAC.Monitor
