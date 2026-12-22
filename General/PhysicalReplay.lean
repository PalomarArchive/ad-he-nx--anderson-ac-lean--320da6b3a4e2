module

public import General.Restart
public import General.Gates
public import General.ConcreteTraceReplay
public import General.Numerical

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
From a finite replay to the general-density spectral assertion.
The preliminary sweep, the detection rule for ordinary and final jobs,
the adaptive heat estimate, the counting of live sites, and the conversion
of the final local tests to resolvent estimates are all carried out here
or in the imported modules.
-/
noncomputable section
namespace Anderson
open MeasureTheory Scales Scheduling Filter AndersonAC AndersonAC.AgentS45
open OAI.Anderson Split Sweep
open Scheduling.Schedule

namespace Scheduling

theorem RareBlocks.smaller {P : Law} {d m : ℕ} {W : Split P (rarity d)}
    {C a c g : ℝ} {T : ∀ j : Block d m g, PreScore j C} (h : RareBlocks W T a)
    (hc : c ≤ a) : RareBlocks W T c := by
  intro j U hU
  refine (h j U hU).trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))))

end Scheduling

/-- Finite physical jobs after deletion. Constants for the residual
estimate must be uniform in the coupling and volume. The monitor budget
may depend on the chosen local limits at the final level. -/
def LaterSweeps (e₂ : ℝ) : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ P : Law, P.mean = 0 → P.variance = 1 →
  ∀ W : Split P (rarity d), ∀ A K p a : ℝ, 1 ≤ A → A ≤ K → 0 < p → 0 < a →
  ∃ C q B : ℝ, 1 ≤ C ∧ 0 < q ∧ 1 ≤ B ∧
  ∀ H ≥ B, ∃ S t : ℝ, 4*A ≤ S ∧ 0 < t ∧
  ∀ g : ℝ, 0 < g → g < t → ∀ E ∈ energyWindow d e₂, ∀ᶠ m : ℕ in atTop,
  ∀ (r : ℂ) (T : ∀ j : Block d m g, PreScore j S) (U : Anchors d m g),
    Prepared W A E p a r T →
    (∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
      Reentry E (initial g m) K (firstState T ω)) →
    ∃ (D : Decisions (Sample d m)) (R : Replay.Record d m),
      (∀ i, shuffled D W g S i ∨ Replay.heat W (logbook D) g q i) ∧
      Replay.LocalResidual W T U (logbook D) R E C H

set_option maxHeartbeats 2600000 in
theorem LaterSweeps.numerical {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (h : LaterSweeps e₂) : NumericalTrials e₂ := by
  intro d hd P hm hv W
  have hd' : 1 ≤ d := by omega
  have hd'' : 2 ≤ d := by omega
  obtain ⟨A,K,p,a,δ,hA,hK,hp,ha,hδ,hstart⟩ := first_sweep hd he W
  obtain ⟨C,q,B,hC,hq,_,hstage⟩ := h d hd P hm hv W A K p a hA hK hp ha
  obtain ⟨B',_,hdiag⟩ := Replay.diagonal_of_local W hC
  let H := max B B'
  obtain ⟨S,t,hS,ht,hsmall⟩ := hstage H (le_max_left _ _)
  have hS' : 1 ≤ S := by linarith
  obtain ⟨v,hv',hest⟩ := Replay.mixed_estimates (H := S) W hS'
  let c := min a (min (eta/4) (min (tagExponent d/4) (q/2)))
  have hη := eta_pos
  have htag : 0 < tagExponent d := div_pos (Split.nu_range hd').1 (by norm_num)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨hca,hce,hct,hcq⟩ :
      c ≤ a ∧ c ≤ eta/4 ∧ c ≤ tagExponent d/4 ∧ c ≤ q/2 := by
    simpa only [c,le_min_iff] using le_refl c
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd'
  let u := min ((4:ℝ)⁻¹^d) (min (1/2) (min δ (min t v)))
  have hu : 0 < u := by unfold u; positivity
  refine ⟨d,tagExponent d,c,3,u,hdR,hc,by linarith,le_rfl,by norm_num,hu,?_⟩
  intro g hg hgu
  simp only [u,lt_min_iff] at hgu
  obtain ⟨hgn,hgs,hgδ,hgt,hgv⟩ := hgu
  have hk := depth_growth d hg hgn.le
  refine ⟨residualBounds hC,fun E hE => ?_⟩
  filter_upwards [hsmall g hg hgt E hE,hdiag H (le_max_right _ _) g hg hgs.le,
    eventually_ge_atTop (4*startDepth g)] with m hbody hfinal hvol
  obtain ⟨r,hr⟩ := hstart g hg hgδ m hvol E hE
  obtain ⟨T,hT,hentry⟩ := hr S hS
  obtain ⟨U⟩ := anchors_exist (g := g) (m := m) hd' (by omega) (by omega)
  obtain ⟨D,R,hjobs,hres⟩ := hbody r T U hT hentry
  have hj : Replay.mixed W (logbook D) g S q :=
    fun i => (hjobs i).imp_left (cells_of_shuffled D i)
  have hlocal := hest g hg hgv (by linarith) (by omega) m T (logbook D)
    (tagExponent d) c q (by linarith) hq (by linarith) (hT.rare.smaller hca) hj
  have hend := hfinal T U (logbook D) R E hd'' hk hvol hres
  exact ⟨Tape capacity,inferInstance,ranks capacity,inferInstance,
    ⟨Replay.trial W T U (logbook D) R hd'' hg hk hvol (le_refl (d:ℝ)) hend hlocal⟩⟩

theorem LaterSweeps.interval {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (h : LaterSweeps e₂) : IntervalClaim e₂ :=
  (h.numerical he).interval he.1

theorem LaterSweeps.tup0035 {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (h : LaterSweeps e₂) : TUP0035 :=
  (h.numerical he).tup0035 he.1

end Anderson
