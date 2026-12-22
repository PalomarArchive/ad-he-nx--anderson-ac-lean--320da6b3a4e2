module

public import General.ConcreteContinuationStage
public import General.ConcreteContinuationCertificate
public import General.Program
public import General.NormalizedInput

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Final residual pass on the actual state of an arbitrary history.
The only pathwise estimates requested are on the pre-residual state and
the two cumulative error records. Every scalar is the actual residual,
and every terminal set under consideration may depend on the sample. -/

noncomputable section
namespace Anderson
open MeasureTheory Scales Split Scheduling OAI.Anderson AndersonAC Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Sweep

variable {P : Law} {d m : ℕ} (W : Split P (rarity d))
variable (g E : ℝ) (ω : Sample d m) (A : Finset (Torus d m)) (r : A → ℂ)

def residualInput (i : Torus d m) := W.last g (m - startDepth g) (ω.2 i).2.2

def residual : SplitSweep A :=
  split (W.physical d m g ω - (E:ℂ) • 1) A r (residualInput W g ω) (2*height g m) (1/2)

variable {W g E ω A r}

theorem residual_envelope (hg : 0 < g) (hs : g ≤ 1/2) (hm : startDepth g ≤ m) :
    let D := residual W g E ω A r
    ∀ i, |D.ξ i| ≤ W.inputConstant * S45.logFactor D.t ^2 * Real.sqrt D.t := by
  intro D i
  have hh := W.last_envelope hg hs (m - startDepth g) (ω.2 i.val).2.2
  rw [← height_eq hm,← two_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right W.loss_once (Real.sqrt_nonneg _))

theorem residual_before {s : Potential (Torus d m)}
    (h : Potential.Tracks W g ω.2 m s) (hp : s.pending = ∅) :
    Potential.grid s.V - (E:ℂ) • 1 =
      before (W.physical d m g ω - (E:ℂ) • 1) s.live (residualInput W g ω) (1/2) := by
  rw [← Potential.final_grid h hp]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ s.live <;>
      simp [before,matrix,Potential.grid,Potential.lastValues,hi,residualInput,
        show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num] <;> ring
  · simp [before,matrix,Potential.grid,hij]

theorem residual_small (g : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, 2 * height g m < t := by
  have hl : Tendsto (fun m => 2 * height g m) atTop (𝓝 0) := by
    have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1/4:ℝ) < 1)).const_mul (2 * factor g)
    simpa only [height,factor,one_div,inv_pow,div_eq_mul_inv,mul_assoc,mul_zero,one_mul] using hu
  exact hl.eventually (gt_mem_nhds ht)

end Sweep

namespace Scheduling.Schedule.Program
open Sweep

variable {P : Law} {d m : ℕ} {H g Ch : ℝ} {W : Split P (rarity d)}
variable {T : ∀ j : Block d m g, PreScore j H} {U : Anchors d m g}

/-- On paths that pass all final tests, the terminal order must consume
all ordinary ports with the J and lag records bounded at every prefix. -/
def Residual (R : Program W T U Ch) (E C : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (R.states m ω).pending = ∅ →
    (∀ x, ω ∉ R.J.event ((m,2),x)) →
    let s := R.states m ω
    let B₀ := Potential.grid s.V - (E:ℂ) • 1
    ∃ r : s.live → ℂ, Entry B₀ s.live r (2*height g m) C ∧
      let D := Sweep.residual W g E ω s.live r
      (D.base Finset.univ).g = (activeState B₀ s.live r (2*height g m)).g →
      D.Physical C → D.Start →
      (∀ i, |D.ξ i| ≤ W.inputConstant * S45.logFactor D.t ^2 * Real.sqrt D.t) →
      D.Successful

theorem tracks (R : Program W T U Ch) (hg : 0 < g) (hm : startDepth g ≤ m) :
    ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
      Potential.Tracks W g ω.2 m (R.states m ω) := by
  filter_upwards [R.ordinary] with ω hw
  exact tracked_history W T ω hg hm (fun j => R.states j ω) (R.first ω)
    (fun j h h' => (R.actions j h h' ω).phase (hw j h h')) m hm le_rfl

set_option maxHeartbeats 1500000 in
theorem diagonal_of_residual {C : ℝ} (hC : 1 ≤ C) (g : ℝ) (hg : 0 < g) (hs : g ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop,
    ∀ {P : Law} {d : ℕ} {H Ch : ℝ} {W : Split P (rarity d)}
      {T : ∀ j : Block d m g, PreScore j H} {U : Anchors d m g}
      (R : Program W T U Ch) (E : ℝ),
    (∀ ω, Fintype.card (Torus d m) ≤ 2 * (R.states m ω).live.card) →
    R.Residual E C → R.diagonal E (residualBounds hC) := by
  obtain ⟨t₀,ht₀,hfin⟩ := residual_diagonal hC
  filter_upwards [residual_small g ht₀,eventually_ge_atTop (startDepth g)] with m hsmall hm
  intro P d H Ch W T U R E hsize hpass
  filter_upwards [hpass,R.tracks hg hm,W.terminal_inverses (ranks capacity) d m hg E,
    W.exact_matrix (ranks capacity) d m g] with ω hw htrack hi hH
  intro hp hok
  obtain ⟨r,hentry,hclose⟩ := hw hp hok
  let s := R.states m ω
  let B := W.physical d m g ω - (E:ℂ) • 1
  let D := Sweep.residual W g E ω s.live r
  have hsymm := W.physical_symm d m g ω
  have hh := SolS9.periodicHamiltonian_isHermitian_proof d m (g*P.R) (W.trueConfig d m ω)
  rw [hH] at hh
  have hbs : B.IsSymm := hsymm.sub (Matrix.isSymm_one.smul _)
  have hbh : B.IsHermitian := hh.sub (by simp [Matrix.IsHermitian])
  have ht : 0 < height g m := by unfold height; positivity
  have hphys : D.Physical C := hentry.physical (by positivity) (by norm_num) hC hbs hbh _
  have he := residual_before (E := E) htrack hp
  have hstart : D.Start := hentry.start he
  exact hfin _ _ E _ s.live r _ ht hsmall hsymm hh hi (hsize ω) hphys hstart
    (hclose (split_start_matrix he) hphys hstart (residual_envelope hg hs hm))

end Scheduling.Schedule.Program
end Anderson
