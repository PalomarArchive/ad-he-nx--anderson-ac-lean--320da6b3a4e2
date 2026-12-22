module

public import General.ConcreteContinuationPrestate
public import General.PortForms

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Direct and transpose tests for local coordinates. Restriction to
live ports is handled by extending charges by zero, and extending trial
potentials by their spatial part. Neither operation changes site labels. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I V P : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype P] [DecidableEq P]
variable {D : SplitSweep I} {C H b J : ℝ} {Λ : Form I}
variable {d : ℕ} {t : ℝ} {dist : P → P → ℝ}

theorem extend_spatial {M : RMat P} {L : Finset P} {N : RMat L} {ε : ℝ} {G : Form V} (site : P → V)
    (hM : constantKernel M) (h : Comparison M L N ε) (he : 0 ≤ ε ∧ ε ≤ 1/2)
    (hb : 0 < b) (hH : 0 < H) (hG : ∀ v, 0 ≤ G v)
    (hc : formComparable (qform M) (spatialEnergy site b G) H)
    (x : L → ℝ) :
    qform N x ≤ (2*H) * spatialEnergy (fun i : L => site i.val) b G x := by
  apply (div_le_iff₀' (by positivity : 0 < 2 * H)).mp
  apply le_csInf
  · exact ⟨_,x,0,fun _ => by simp,rfl⟩
  rintro a ⟨α,v,hf,rfl⟩
  let f := fun i => zeroLoad L α i + v (site i)
  have hext (i : L) : f i.val = x i := by simp [f,zeroLoad,hf]
  have ha := spatial_upper site hb hG f (zeroLoad L α) v (fun _ => rfl)
  rw [load_two] at ha
  have hu := (hc f).2.trans (mul_le_mul_of_nonneg_left ha hH.le)
  rw [div_le_iff₀' (by positivity)]
  linarith [direct_compare hM h he x f hext]

theorem extend_coords (G : TileCover (P:=P) (I:=V) d t b H dist) (hb : 0 < b)
    (hG : ∀ v, 0 ≤ G.energy v) (j : Fin G.count) (L : Finset P)
    (y : Fin (G.dim j) → ℝ) :
    spatialEnergy (fun x : L => G.site x.val) b G.energy
      (((G.coords j).B.submatrix (Subtype.val : L → P) id) *ᵥ y) ≤ H * l2sq y := by
  obtain ⟨α,v,he,ha⟩ := G.local_split j y
  refine (spatial_upper _ hb hG _ (fun i : L => α i.val) v (fun i => he i.val)).trans ?_
  have hn : l2sq (fun i : L => α i.val) ≤ l2sq α := by
    unfold l2sq
    rw [Finset.sum_coe_sort L (fun i => ‖α i‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  linarith

theorem upper_coords (G : TileCover (P:=P) (I:=V) d t b H dist) (hb : 0 < b)
    (hG : ∀ v, 0 ≤ G.energy v) (hH : 0 < H)
    {M : RMat P} (hc : formComparable (qform M) (spatialEnergy G.site b G.energy) H)
    (i : Fin G.count) (y : Fin (G.dim i) → ℝ) :
    qform M ((G.coords i).B *ᵥ y) ≤ H^2 * l2sq y := by
  obtain ⟨α,v,he,ha⟩ := G.local_split i y
  have hu := (spatial_upper _ hb hG _ α v he).trans ha
  rw [sq H,mul_assoc H H]
  exact (hc _).2.trans (mul_le_mul_of_nonneg_left hu hH.le)

theorem Physical.lifted_coarse (h : D.Physical C) (h₀ : D.Start) (he : D.Fourier C Λ)
    (ht : power D.t kappa ≤ 1/2) (y : I × Bool → ℝ) (hy : neutral y) :
    D.lifted.X D.t y ≤ 2*(2*C)^2 * D.portDual Λ y := by
  have hC := h.constant
  have hp : 0 < 2*C := by linarith
  have hw : (∑ i, y i ^ 2 / (D.ref i).im ^ 2) ≤ (2*C)^2 * l2sq y := by
    unfold l2sq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : 0 < (D.ref i).im := lt_of_lt_of_le (by positivity) (h.broad_ports i).2
    have hu := (div_le_iff₀ hp).mp (h.broad_ports i).2
    rw [Real.norm_eq_abs,sq_abs,div_le_iff₀ (by positivity)]
    calc
      _ = y i ^ 2 * 1 := by ring
      _ ≤ y i ^ 2 * ((D.ref i).im * (2*C))^2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hu) (sq_nonneg _)
      _ = _ := by ring
  have hx := mul_le_mul (show 1 + 1.1 * power D.t kappa ≤ 2 by linarith) hw
    (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have hz : 0 ≤ D.siteForm Λ y := he.positive _ (AgentS45.sumCharge_neutral D.portMap y hy)
  have hl := mul_le_mul_of_nonneg_right (show C ≤ 2*(2*C)^2 by nlinarith)
    (mul_nonneg h.ht.le hz)
  unfold portDual
  exact (h.lifted_sharp h₀ he y hy).trans (by linarith)

theorem Physical.coords_load {δ : I × Bool → I × Bool → ℝ}
    (h : D.Physical C) (h₀ : D.Start) (he : D.Fourier C Λ) (ht : power D.t kappa ≤ 1/2)
    (G : TileCover (P:=I × Bool) (I:=V) d t b H δ) (hb : 0 < b)
    (hG : ∀ v, 0 ≤ G.energy v) (hH : 0 < H) (hJ : H^2 * (2*(2*C)^2) ≤ J)
    (hc : formComparable (qform (D.lifted.D D.t)) (spatialEnergy G.site b G.energy) H)
    (i : Fin G.count) (L : Finset (I × Bool)) (y : L → ℝ) (hy : neutral y) :
    l2sq (((G.coords i).B.submatrix (Subtype.val : L → I × Bool) id)ᵀ *ᵥ y) ≤
      J * pull L (D.portDual Λ) y := by
  rw [submatrix_load]
  have hn := load_neutral hy
  have hm := upper_coords G hb hG hH hc i
  have ha := from_extension _ (h.lifted_constant h₀ he.kernel) (sq_pos_of_pos hH) hm _ hn
  have hz : 0 ≤ D.portDual Λ (zeroLoad L y) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg h.ht.le
      (he.positive _ (AgentS45.sumCharge_neutral D.portMap _ hn)))
  exact ha.trans ((mul_le_mul_of_nonneg_left (h.lifted_coarse h₀ he ht _ hn)
    (sq_nonneg H)).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hJ hz))

end Anderson.Sweep.SplitSweep
