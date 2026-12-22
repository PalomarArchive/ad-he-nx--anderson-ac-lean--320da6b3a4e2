module

public import General.ConcreteLayoutRound
public import General.ConcreteComparisonPositioned
public import General.ConcreteProgramPhysical

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Physical rounds on a fixed live set and a fixed pending set. The entry
operator is the Schur complement of the incoming potential, damped by
the canonical reference. These data are adapted to each job even when
the pending sites have already exposed their entire streams.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j : ℕ} {g H : ℝ} {S : Finset (Torus d m)}
variable (B : StageBoxes d m j g H S) (U : Anchors d m g) (W : Split P (rarity d))
variable (C E K : ℝ) (A : Finset (Torus d m)) (V : Sample d m → Torus d m → ℝ)

def reveal (S A : Finset (Torus d m)) (x : Numbers S) := decide (physicalSite S x ∉ A)

def reference (S : Finset (Torus d m)) (E t K : ℝ) (A : Finset (Torus d m))
    (V : Sample d m → Torus d m → ℝ) (ω : Sample d m) (x : S) :=
  Recenter.canonical E t K ⟨S,A,V ω⟩ x.val

def denominator (S : Finset (Torus d m)) (E t K : ℝ) (A : Finset (Torus d m))
    (V : Sample d m → Torus d m → ℝ) (ω : Sample d m) :=
  SolS78.activeSchur (Potential.grid (V ω) - (E:ℂ) • 1) S -
    Matrix.diagonal (fun x => (t:ℂ) * reference S E t K A V ω x)

def ordinaryRound (hj : startDepth g ≤ j) (hm : j ≤ m) (hc : 10*H ≤ C) :
    B.Round U W C where
  scale := j+1
  lane := 0
  start := hj
  stop := hm
  rate := le_rfl
  room := hc
  active := reveal S A
  more := true
  f := W.reveal.ordinary g (height g m) (j-startDepth g)
  mode := .ordinary j
  tail := by
    intro _
    let _ : MeasurableSpace Stream := past (j-startDepth g+1)
    exact measurable_const.mul ((W.reveal.adapted _).sub
      ((W.reveal.adapted _).mono (past_mono (Nat.le_succ _)) le_rfl))
  θ := fraction g j m
  M₀ := denominator S E (level g j m) K A V
  r := reference S E (level g j m) K A V

def finalRound (B : StageBoxes d m m g H S) (U : Anchors d m g) (W : Split P (rarity d))
    (C E K : ℝ) (A : Finset (Torus d m)) (V : Sample d m → Torus d m → ℝ)
    (hm : startDepth g ≤ m) (hc : 10*H ≤ C) : B.Round U W C where
  scale := m
  lane := 2
  start := hm
  stop := le_rfl
  rate := Nat.le_succ _
  room := hc
  active := reveal S A
  more := false
  f := W.last g (m-startDepth g)
  mode := by
    rw [level,← height_eq hm,← two_mul]
    exact .last
  tail := fun h => (Bool.false_ne_true h).elim
  θ := 1/2
  M₀ := denominator S E (level g m m) K A V
  r := reference S E (level g m m) K A V

variable {A V C E K U W B}

theorem entry_data_known {t : ℝ} (ht : 0 < t) (hK : 0 < K) (S : Finset (Torus d m))
    (E : ℝ) (A : Finset (Torus d m)) {ℱ : MeasurableSpace (Sample d m)}
    (hV : Measurable[ℱ] V) :
    Measurable[ℱ] (denominator S E t K A V) ∧ Measurable[ℱ] (reference S E t K A V) := by
  let _ : MeasurableSpace (Sample d m) := ℱ
  have hr : Measurable (reference S E t K A V) := by
    have hh := Recenter.measurable_canonical E ht hK
      (fun ω : Sample d m => ⟨S,A,V ω⟩) (fun i => formula_const (i ∈ S)) hV
    exact Measurable.of_eval fun x => (measurable_pi_apply x.val).comp hh
  have hh : Measurable (fun ω => Potential.grid (V ω) - (E:ℂ) • 1) := by
    refine Measurable.of_eval_matrix _ fun x y => ?_
    simp only [Matrix.sub_apply, Potential.grid]
    refine Measurable.sub (Measurable.add measurable_const ?_) measurable_const
    by_cases h : x = y
    · simp only [h, ite_true]
      exact Complex.measurable_ofReal.comp ((measurable_pi_apply y).comp hV)
    · simp only [h, ite_false]
      exact measurable_const
  refine ⟨((Recenter.measurable_schur S).comp hh).sub (Measurable.of_eval_matrix
    (fun ω => Matrix.diagonal (fun x => (t:ℂ) * reference S E t K A V ω x)) ?_),hr⟩
  intro x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq]
    exact measurable_const.mul ((measurable_pi_apply x).comp hr)
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact measurable_const

theorem adapted (R : B.Round U W C) {first : ℕ}
    (hactive : R.active = reveal S A)
    (hfirst : ∀ i, first ≤ R.job i) (hV : Measurable[info g first (liveAccess g j S A)] V)
    (hK : 0 < K) (hM : R.M₀ = denominator S E (level g j m) K A V)
    (hr : R.r = reference S E (level g j m) K A V) : R.Adapted := by
  have hl (i) : info g first (liveAccess g j S A) ≤ R.memory (R.job i) := by
    refine info.weaken (hfirst i) ?_
    rintro x n ⟨y,rfl,ha,hh⟩
    rw [hactive] at ha
    have hy : physicalSite S y ∉ A := of_decide_eq_true ha
    refine ⟨j-startDepth g,?_,(location S y).property,hy,rfl⟩
    rcases hh with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact le_rfl
    · exact Nat.le_succ _
  obtain ⟨hm,hd⟩ := entry_data_known B.positive hK S E A hV
  exact ⟨fun i => hM.symm ▸ hm.mono (hl i) le_rfl,fun i => hr.symm ▸ hd.mono (hl i) le_rfl⟩

variable (B U W C E K A V)

theorem ordinary_adapted (hj : startDepth g ≤ j) (hm : j ≤ m) (hc : 10*H ≤ C)
    (hK : 0 < K) {first : ℕ}
    (hfirst : ∀ i, first ≤ (B.ordinaryRound U W C E K A V hj hm hc).job i)
    (hV : Measurable[info g first (liveAccess g j S A)] V) :
    (B.ordinaryRound U W C E K A V hj hm hc).Adapted :=
  adapted (E := E) _ rfl hfirst hV hK rfl rfl

theorem final_adapted (B : StageBoxes d m m g H S) (U : Anchors d m g) (W : Split P (rarity d))
    (C E K : ℝ) (A : Finset (Torus d m)) (V : Sample d m → Torus d m → ℝ)
    (hm : startDepth g ≤ m) (hc : 10*H ≤ C)
    (hK : 0 < K) {first : ℕ}
    (hfirst : ∀ i, first ≤ (B.finalRound U W C E K A V hm hc).job i)
    (hV : Measurable[info g first (liveAccess g m S A)] V) :
    (B.finalRound U W C E K A V hm hc).Adapted :=
  adapted (E := E) _ rfl hfirst hV hK rfl rfl

theorem ordinary_exit (hj : startDepth g ≤ j) (hm : j ≤ m) (hc : 10*H ≤ C) (last : ℕ) :
    (B.ordinaryRound U W C E K A V hj hm hc).memory last ≤
      info g last (liveAccess g (j+1) S A) := by
  refine info.weaken le_rfl ?_
  rintro x n ⟨hx,ha,rfl⟩
  let y := Fintype.equivFin ↥S ⟨x,hx⟩
  have he : physicalSite S y = x := congrArg Subtype.val
    ((Fintype.equivFin ↥S).symm_apply_apply ⟨x,hx⟩)
  have hy : reveal S A y = true := decide_eq_true (by rwa [he])
  exact ⟨j-startDepth g+1,by omega,y,he,hy,Or.inr ⟨rfl,rfl⟩⟩

end Anderson.Scheduling.Schedule.Replay.StageBoxes
