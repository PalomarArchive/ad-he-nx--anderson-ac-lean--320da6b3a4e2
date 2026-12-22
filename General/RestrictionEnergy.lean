module

public import General.ClosedEnergy
public import General.DualTransport
public import General.ZeroLoad

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Transfer from the dual inequality on extended neutral charges to
the direct inequality on arbitrary extensions of live potentials. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

theorem charge_neutral (M : RMat I) (h : constantKernel M) (x : I → ℝ) :
    neutral (M *ᵥ x) := by
  let e : I → ℝ := fun _ => 1
  have hp : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simpa [Matrix.isHermitian_iff_isSymm] using h.1,fun v => ?_⟩
    simpa only [qform,dotProduct,star_trivial] using h.2.1 v
  have hz : M *ᵥ e = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    simpa [dotProduct,qform] using (h.2.2 e).mpr ⟨1,fun _ => rfl⟩
  have hzero : dotProduct e (M *ᵥ x) = 0 := by
    have he : dotProduct e (M *ᵥ x) = dotProduct x (M *ᵥ e) :=
      h.1.dotProduct_mulVec_comm.symm
    rw [he,hz,dotProduct_zero]
  simpa [dotProduct,e,neutral] using hzero

theorem dual_exact (M : RMat I) (h : constantKernel M) (x : I → ℝ) :
    dualForm (qform M) (M *ᵥ x) ≤ qform M x := by
  apply csSup_le
  · exact ⟨_,x,rfl⟩
  rintro a ⟨z,rfl⟩
  have he := h.2.1 (z-x)
  change 0 ≤ dotProduct (z-x) (M *ᵥ (z-x)) at he
  rw [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub] at he
  have hh : dotProduct x (M *ᵥ z) = dotProduct z (M *ᵥ x) :=
    h.1.dotProduct_mulVec_comm.symm
  rw [hh] at he
  change 2 * dotProduct (M *ᵥ x) z - dotProduct z (M *ᵥ z) ≤ dotProduct x (M *ᵥ x)
  rw [dotProduct_comm (M *ᵥ x)]
  linarith

theorem load_pair (L : Finset I) (y : L → ℝ) (f : I → ℝ) :
    dotProduct (zeroLoad L y) f = dotProduct y (fun i => f i.val) :=
  load_sum L y (fun i a => a * f i) (fun i => zero_mul _)

theorem direct_compare {M : RMat I} {L : Finset I} {N : RMat L} {ε : ℝ}
    (hM : constantKernel M) (h : Comparison M L N ε) (he : 0 ≤ ε ∧ ε ≤ 1/2)
    (x : L → ℝ) (f : I → ℝ) (hf : ∀ i : L, f i.val = x i) :
    qform N x ≤ 2 * qform M f := by
  let y := N *ᵥ x
  have hy : neutral y := charge_neutral N h.1 x
  have ha := Monitor.test_le_sup hM (load_neutral hy) f
  rw [load_pair,show (fun i : L => f i.val) = x from funext hf,dotProduct_comm y x] at ha
  have hb : dualForm (qform M) (zeroLoad L y) / (1 + ε) ≤ qform N x :=
    (h.2 y hy).1.trans (dual_exact N h.1 x)
  have hc := (div_le_iff₀ (by linarith [he.1] : 0 < 1 + ε)).mp hb
  change 2 * qform N x - qform M f ≤ _ at ha
  nlinarith [h.1.2.1 x,he.2]

end Anderson.Sweep
