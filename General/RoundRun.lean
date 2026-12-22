module

public import General.Round

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Run the whole row of tiles, including fallbacks, by well-founded
recursion on their physical addresses. Every incoming denominator is
a function of earlier outputs alone, whether or not they were retried.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes.Round
open Scales Split MeasureTheory Function Set OAI.Anderson AndersonAC AndersonAC.S45 Seeds
open scoped Classical
set_option maxHeartbeats 1500000

variable {P : Law} {d m j : ℕ} {g H C : ℝ} {S : Finset (Torus d m)}
variable [Nonempty ↥S] {B : StageBoxes d m j g H S}
variable {W : Split P (rarity d)} {U : Anchors d m g} {R : B.Round U W C}
variable {i : B.Used}

structure Packet (h : R.Adapted) (i : B.Used) where
  entry : R.Input i
  retry : (entry.trial h).Replacement (entry.ready h) rfl

variable {h : R.Adapted}

abbrev Table (h : R.Adapted) := ∀ i : B.Used, Packet h i

def outputs (F : Table h) (ω : Sample d m) (x : S) :=
  (F (B.atTile x)).retry.value (Fintype.equivFin ↥S x) ω

def Consistent (F : Table h) : Prop :=
  ∀ i ω, (F i).entry.M ω = B.incoming U i.val R.θ (R.M₀ ω) (R.r ω) (outputs F ω)

theorem number_mem (x : S) : Fintype.equivFin ↥S x ∈ B.numbered (B.atTile x).val :=
  Finset.mem_map.mpr ⟨x,B.mem_owner x,rfl⟩

theorem outputs_known (F : Table h) (x : S) {a : ℕ} (hx : R.job (B.atTile x) < a) :
    Measurable[R.memory a] fun ω => outputs F ω x :=
  (F _).retry.output ((F _).entry.recorded h hx) (number_mem _)

theorem outputs_tile (F : Table h) (i : B.Used) (x : Numbers S)
    (hx : x ∈ B.numbered i.val) (ω : Sample d m) :
    outputs F ω (location S x) = (F i).retry.value x ω := by
  unfold outputs
  have he : B.atTile (location S x) = i := atTile_eq ((numbered_iff _ _).mp hx)
  subst i
  exact congrArg (fun y => (F (B.atTile (location S x))).retry.value y ω) (Equiv.apply_symm_apply _ _)

section Construction

variable (i : B.Used) (prev : ∀ a : B.Used, R.job a < R.job i → Packet h a)

def earlierInputs (ω : Sample d m) (x : S) :=
  if hx : R.job (B.atTile x) < R.job i then
    (prev (B.atTile x) hx).retry.value (Fintype.equivFin ↥S x) ω else 0

theorem prefix_known (x : S) :
    Measurable[R.memory (R.job i)] (fun ω => earlierInputs i prev ω x) := by
  unfold earlierInputs
  by_cases hx : R.job (B.atTile x) < R.job i
  · simp only [dif_pos hx]
    exact (prev _ hx).retry.output ((prev _ hx).entry.recorded h hx) (number_mem _)
  · simp only [dif_neg hx]
    exact @measurable_const _ _ _ (R.memory (R.job i)) _

def input : R.Input i where
  M := fun ω => B.incoming U i.val R.θ (R.M₀ ω) (R.r ω) (earlierInputs i prev ω)
  known := by
    let : MeasurableSpace (Sample d m) := R.memory (R.job i)
    unfold incoming
    refine Measurable.of_eval_matrix _ fun x y => ?_
    simp only [Matrix.add_apply]
    apply Measurable.add (h.matrix i).eval_matrix
    by_cases hxy : x = y
    · subst y
      simp only [Matrix.diagonal_apply_eq]
      by_cases hx : B.rank U (B.owner x) < B.rank U i.val
      · simp only [hx,ite_true]
        exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (prefix_known i prev x))).add
          (measurable_const.mul ((measurable_pi_apply x).comp (h.diagonal i)))
      · simp only [hx,ite_false]
        exact measurable_const
    · simp only [Matrix.diagonal_apply_ne _ hxy]
      exact measurable_const

def build (hc : CanRepair W (2*d) g C) (h : R.Adapted) (i : B.Used)
    (prev : ∀ a : B.Used, R.job a < R.job i → Packet h a) : Packet h i :=
  ⟨input i prev,Classical.choice (((input i prev).trial h).repair hc ((input i prev).ready h) rfl)⟩

end Construction

theorem run (hc : CanRepair W (2*d) g C) (h : R.Adapted) :
    ∃ F : Table h, Consistent F := by
  let rel := (measure R.job).wf
  let F : Table h := rel.fix (C := Packet h) (build hc h)
  refine ⟨F,fun i ω => ?_⟩
  have he : F i = build hc h i (fun a _ => F a) := WellFounded.fix_eq rel (build hc h) i
  rw [he]
  change B.incoming _ _ _ _ _ (earlierInputs i (fun a _ => F a) ω) = _
  unfold incoming
  congr 2
  funext x
  by_cases hx : B.rank U (B.owner x) < B.rank U i.val
  · have hj : R.job (B.atTile x) < R.job i := (R.job_lt _ _).mpr hx
    simp only [earlierInputs,dif_pos hj,outputs]
  · simp [hx]

end Anderson.Scheduling.Schedule.Replay.StageBoxes.Round
