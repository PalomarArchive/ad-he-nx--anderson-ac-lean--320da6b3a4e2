module

public import General.ConcreteContinuationRows
public import AndersonAC.S45.DuplicationProof
public import AndersonAC.S45.SweepEndpointProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial inverse energy of the two-port state. The sharp coefficient
of the diagonal charge cost is preserved under duplication. The nonlocal
term only sees the sum of the two charges at a site. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

def portMap : PortMap (I × Bool) I := ⟨Prod.fst, fun x => D.weight x.2⟩

def siteForm (Λ : Form I) : Form (I × Bool) := fun y => Λ (D.portMap.sumCharge y)

def portDual (Λ : Form I) : Form (I × Bool) := fun y => l2sq y + D.t * D.siteForm Λ y

structure Fourier (C : ℝ) (Λ : Form I) : Prop where
  kernel : constantKernel ((D.base Finset.univ).D D.t)
  sharp : ∀ y, neutral y → (D.base Finset.univ).X D.t y ≤
    (1 + 1.1 * power D.t kappa) * (∑ i, y i ^ 2 / (D.r i).im ^ 2) + C * D.t * Λ y
  positive : ∀ y, neutral y → 0 ≤ Λ y
  bound : ∀ y, neutral y → Λ y ≤ C * power (l1 y) (4/3) * power (l2sq y) (1/3)
  volume : 1 / (Fintype.card I : ℝ) ≤ C * power D.t (1 + S45.delta + kappa)

theorem port_charge (y : I × Bool → ℝ) (i : I) :
    D.portMap.sumCharge y i = y (i,true) + y (i,false) := by
  unfold PortMap.sumCharge
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [portMap]
  · intro j _ hj
    simp [portMap,hj]
  · simp

theorem charge_one (y : I × Bool → ℝ) : l1 (D.portMap.sumCharge y) ≤ l1 y := by
  unfold l1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [D.port_charge,Fintype.sum_bool]
  exact norm_add_le _ _

theorem charge_two (y : I × Bool → ℝ) : l2sq (D.portMap.sumCharge y) ≤ 2 * l2sq y := by
  unfold l2sq
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [D.port_charge,Fintype.sum_bool]
  simp only [Real.norm_eq_abs,sq_abs]
  nlinarith [sq_nonneg (y (i,true) - y (i,false))]

theorem base_r (i : I) : (D.base Finset.univ).r i = D.r i := by
  simp [base,scale,mass]

theorem lifted_eq : D.lifted = D.portMap.liftState (D.base Finset.univ) := by
  have he : D.lifted.g = (D.portMap.liftState (D.base Finset.univ)).g :=
    Matrix.ext D.lifted_entry
  have hr : D.lifted.r = (D.portMap.liftState (D.base Finset.univ)).r := by
    funext x
    change D.ref x = (D.weight x.2 : ℂ)^2 * (D.base Finset.univ).r x.1
    rw [D.base_r]; rfl
  change S45.State.mk D.lifted.g D.lifted.r = S45.State.mk _ _
  rw [he,hr]; rfl

variable {D} {C : ℝ} {Λ : Form I}

theorem Start.fixed (hs : D.Start) (i : I) :
    (D.base Finset.univ).g i i = (D.base Finset.univ).r i := (hs.1 i).trans (D.base_r i).symm

namespace Physical
variable (h : D.Physical C)
include h

theorem mass_one (i : I) : D.portMap.mass i = 1 := by
  unfold PortMap.mass
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [portMap,h.weight_four,share]
  · intro j _ hj
    simp [portMap,hj]
  · simp

theorem weight_pos (x : I × Bool) : 0 < D.portMap.weight x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith [(h.share_bounds x.2).1]))

theorem base_pos (i : I) : 0 < (D.base Finset.univ).p i := by
  rw [State.p,D.base_r]
  have hc := zero_lt_one.trans_le h.constant
  exact lt_of_lt_of_le (by positivity) (h.broad i).2

theorem lifted_constant (hs : D.Start) (he : constantKernel ((D.base Finset.univ).D D.t)) :
    constantKernel (D.lifted.D D.t) := by
  rw [D.lifted_eq]
  exact AgentS45.lifted_kernel D.portMap _ _ h.mass_one h.weight_pos h.base_pos he
    (AgentS45.State.D_symm _ _ (AgentS45.lifted_g_symm _ _ (h.base_symm _)))
    (AgentS45.duplication_algebraic _ _ _ h.mass_one hs.fixed).2.2.2.2

theorem lifted_sharp (hs : D.Start) (he : D.Fourier C Λ) (y : I × Bool → ℝ) (hy : neutral y) :
    D.lifted.X D.t y ≤
    (1 + 1.1 * power D.t kappa) * (∑ i, y i ^ 2 / (D.ref i).im ^ 2) + C * D.t * D.siteForm Λ y := by
  change D.lifted.X D.t y ≤
    (1 + 1.1 * power D.t kappa) * (∑ i, y i ^ 2 / D.lifted.p i ^ 2) + C * D.t * D.siteForm Λ y
  rw [D.lifted_eq]
  exact AgentS45.duplication_sharp_proof _ _ _ _ _ Λ h.ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.1) (Real.rpow_nonneg h.ht.le _))
    (zero_le_one.trans h.constant) h.mass_one h.weight_pos hs.fixed h.base_pos he.kernel
    (fun z hz => by simpa only [State.p,D.base_r,AgentS45.power_rpow] using he.sharp z hz) y hy

theorem port_fourier (he : D.Fourier C Λ) (y : I × Bool → ℝ) (hy : neutral y) :
    D.siteForm Λ y ≤ 2 * C * power (l1 y) (4/3) * power (l2sq y) (1/3) := by
  have hc := zero_lt_one.trans_le h.constant
  have hn := AgentS45.sumCharge_neutral D.portMap y hy
  have h₁ : 0 ≤ l1 (D.portMap.sumCharge y) := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h₂ : 0 ≤ l2sq (D.portMap.sumCharge y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₃ : 0 ≤ l2sq y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₄ : 0 ≤ l1 y := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h₅ : (2:ℝ)^(1/3:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (show (1/3:ℝ) ≤ 1 by norm_num)
  refine (he.bound _ hn).trans ?_
  simp only [AgentS45.power_rpow]
  calc
    _ ≤ C * (l1 y) ^ (4/3:ℝ) * (2 * l2sq y) ^ (1/3:ℝ) := by
      gcongr
      · exact D.charge_one _
      · exact D.charge_two _
    _ ≤ C * (l1 y) ^ (4/3:ℝ) * (2 * (l2sq y) ^ (1/3:ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) h₃]; gcongr
    _ = _ := by ring

end Physical
end Anderson.Sweep.SplitSweep
