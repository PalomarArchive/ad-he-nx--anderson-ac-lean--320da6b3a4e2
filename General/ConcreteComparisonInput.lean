module

public import General.ConcreteComparisonPivots
public import General.ConcreteLayoutInput
public import General.ConcreteProgramGuard
public import AndersonAC.AgentS6Budget.Thresholds

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The data of the stopped-trial constructor on an entry history.
The trial uses the actual stream at each queried site, subject to the
principal-minor test in the constructor. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Rescue
open MeasureTheory Scales Split AndersonAC AndersonAC.S78 History CT
open scoped Classical

variable {P : Law} {d m j i : ℕ} {g c K : ℝ} (W : Split P (rarity d))
  {U A' : Sites d m} {qlag : ℝ → ℝ}

def tail (g : ℝ) (j : ℕ) (x : U) (ω : Sample d m) :=
  W.reveal.clearing g (j-startDepth g) (seeds x.val ω)

theorem tail_measurable (g : ℝ) (j : ℕ) (x : U) :
    Measurable (tail W g j x) :=
  (W.reveal.clearing_input g _).measurable.comp
    (W.seeds_preserve (ranks capacity) x.val).measurable

theorem tail_le (w : Window d m j g c K) (x : U) (ω : Sample d m) :
    |tail W g (j+1) x ω| ≤ loss W.C (Scales.level g (j+1) m) * Real.sqrt (Scales.level g (j+1) m) := by
  have hη : 0 ≤ height g m := by unfold height; positivity
  have hj := w.lower
  have hj' := w.upper
  have hle : height g m ≤ residual g (j+1-startDepth g) := by
    rw [height_eq (by omega : startDepth g ≤ m)]
    exact residual_antitone g (Nat.sub_le_sub_right (by omega : j+1 ≤ m) _)
  refine (W.reveal.clearing_bound W.pos w.pos w.small hη hle _).trans ?_
  change Realization.allowance W.C (Scales.level g (j+1) m) ≤ _
  unfold loss Realization.allowance
  have hc := W.pos
  nlinarith [show 0 ≤ W.C * Real.sqrt (Scales.level g (j+1) m) *
    (1 + Real.log (Scales.level g (j+1) m)⁻¹)^2 by positivity]

theorem Window.scale (w : Window d m j g c K) :
    S6.leverageScale (Scales.level g (j+1) m) < 2 ∧ 1 ≤ S6.heatLimit (Scales.level g (j+1) m) := by
  have ht := level_pos w.pos (j+1) m
  have ht' : Scales.level g (j+1) m ≤ 1/2 :=
    (Metric.level_le_start w.pos (w.lower.trans (Nat.le_succ j)) m).trans
      (w.level.trans (by norm_num [Metric.smallLevel]))
  refine ⟨?_,AgentS6Budget.heatLimit_one_le ht ht'⟩
  exact lt_of_le_of_lt (Real.rpow_le_one ht.le (by linarith)
    (show 0 ≤ 1 + S6.e0 by norm_num [S6.e0,S6.delta])) one_lt_two

theorem budget_pos (w : Window d m j g c K) :
    0 < loss W.C (Scales.level g (j+1) m) * Real.sqrt (Scales.level g (j+1) m) := by
  have ht := level_pos w.pos (j+1) m
  have ht' : Scales.level g (j+1) m ≤ 1 :=
    (Metric.level_le_start w.pos (w.lower.trans (Nat.le_succ j)) m).trans
      (w.level.trans Metric.smallLevel_le_one)
  have hl := Real.log_nonneg (one_le_inv₀ ht |>.mpr ht')
  have hc := W.pos
  unfold loss
  positivity

structure Branch (U A' : Sites d m) (g c K : ℝ) (j i : ℕ) (qlag : ℝ → ℝ) where
  core : Finset U
  order : U ≃ Fin (Fintype.card U)
  a : Sample d m → U → ℂ
  M : Sample d m → Matrix U U ℝ
  ref : Measurable[info g i (liveAccess g (j+1) U A')] a
  matrix : Measurable[info g i (liveAccess g (j+1) U A')] M
  symmetry : ∀ ω, (M ω).IsSymm
  hops : ∀ ω, CT.Hops U ((M ω).map Complex.ofReal)
  good : ∀ ω, goodHeat c K (Scales.level g (j+1) m) qlag (a ω) (M ω)

def Branch.input (X : Branch U A' g c K j i qlag) (w : Window d m j g c K) :
    Input U (Sample d m) where
  core := X.core
  order := X.order
  t := Scales.level g (j+1) m
  c := c
  K := K
  L := loss W.C (Scales.level g (j+1) m) * Real.sqrt (Scales.level g (j+1) m)
  M0 := X.M
  r := X.a
  ξ := tail W g (j+1)
  F0 := info g i (liveAccess g (j+1) U A')
  hF := info.ambient
  ht := level_pos w.pos _ _
  hL := budget_pos W w
  hl := w.scale.1
  hN := w.scale.2
  hM := X.symmetry
  hr := fun ω => (X.good ω).1
  hM0 := X.matrix
  hr0 := X.ref
  hξ := fun x => tail_measurable W g (j+1) x
  hbound := tail_le W w

/-- Extend a good measurable branch to the whole sample space, by
using the witnessed input off its domain. -/
def frozen (B : Finset U) (D : Set (Sample d m)) (ω₀ : Sample d m)
    (a : Sample d m → U → ℂ) (M : Sample d m → Matrix U U ℝ)
    (ha : Measurable[info g i (liveAccess g (j+1) U A')] a)
    (hM : Measurable[info g i (liveAccess g (j+1) U A')] M)
    (hs : ∀ ω ∈ D, (M ω).IsSymm) (hh : ∀ ω ∈ D, Hops U ((M ω).map Complex.ofReal))
    (hgood : ∀ ω ∈ D, goodHeat c K (level g (j+1) m) qlag (a ω) (M ω))
    (hw : ω₀ ∈ D) (hD : MeasurableSet[info g i (liveAccess g (j+1) U A')] D) :
    Branch U A' g c K j i qlag where
  core := B
  order := Fintype.equivFin U
  a := freezeAt D ω₀ a
  M := freezeAt D ω₀ M
  ref := by
    let : MeasurableSpace (Sample d m) := info g i (liveAccess g (j+1) U A')
    exact freezeAt_measurable hD ha
  matrix := by
    let : MeasurableSpace (Sample d m) := info g i (liveAccess g (j+1) U A')
    exact freezeAt_measurable hD hM
  symmetry := by
    intro ω
    obtain ⟨z,hz,he⟩ := freezeAt_mem hw ω
    rw [he M]
    exact hs z hz
  hops := by
    intro ω
    obtain ⟨z,hz,he⟩ := freezeAt_mem hw ω
    rw [he M]
    exact hh z hz
  good := freezeAt_good hw hgood

end Anderson.Scheduling.Schedule.Replay.Rescue
