module

public import General.ZeroLoad
public import General.RecordCap

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial Fourier data needed by one-port deletion. The conditions
are imposed at the deterministic starting matrix only. -/
noncomputable section
namespace Anderson.Sweep.Data
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Data ι)

structure Initial (C : ℝ) (Λ V : Form ι) : Prop where
  broad : D.Broad C
  ready : D.Ready
  contraction : ‖D.initialState.K D.t‖ ≤ 1 / 3
  kernel : constantKernel (D.initialState.D D.t)
  sharp : ∀ y, neutral y → D.initialState.X D.t y ≤
    (1 + power D.t kappa) * (∑ i, y i ^ 2 / (D.r i).im ^ 2) + C * D.t * Λ y
  positive : ∀ y, neutral y → 0 ≤ Λ y
  fourier : ∀ y, neutral y → Λ y ≤ C * power (l1 y) (4 / 3) * power (l2sq y) (1 / 3)
  dual : ∀ y, neutral y → V y ≤
    l2sq y + C * D.t * power (l1 y) (4 / 3) * power (l2sq y) (1 / 3)
  volume : 1 / (Fintype.card ι : ℝ) ≤ C * power D.t (1 + S45.delta + kappa)

theorem from_boundary {C a b c : ℝ} {Λ W V : Form ι}
    (h : StageBoundary D.t b C a c Λ W D.initialState) (hc : c ≤ C)
    (hrow : ∀ i, D.initialState.fourthRow D.t Finset.univ i ≤ 3 / 4 * rowCap D.t)
    (hp : ∀ y, neutral y → 0 ≤ Λ y)
    (hf : ∀ y, neutral y → Λ y ≤ C * power (l1 y) (4 / 3) * power (l2sq y) (1 / 3))
    (hd : ∀ y, neutral y → V y ≤
      l2sq y + C * D.t * power (l1 y) (4 / 3) * power (l2sq y) (1 / 3))
    (hv : 1 / (Fintype.card ι : ℝ) ≤ C * power D.t (1 + S45.delta + kappa)) :
    D.Initial C Λ V := by
  refine ⟨fun i => ⟨(h.broad i).1,(h.broad i).2.1⟩,⟨?_,hrow⟩,
    h.K_cap,h.kernel,?_,hp,hf,hd,hv⟩
  · intro i
    have hu : i ∈ (D.live Finset.univ).live := Finset.mem_univ _
    have he := h.fixed_point i
    change mask (D.live Finset.univ).live (D.live Finset.univ).g i i = D.r i at he
    simpa only [mask,pad,hu,dif_pos,restrict,Matrix.submatrix_apply] using he
  · intro y hy
    exact (h.sharp y hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc D.ht.le) (hp y hy)))

end Anderson.Sweep.Data
