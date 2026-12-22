module

public import General.RoundRun
public import General.ConcreteLayoutCommit

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Match each local computation to the same physical two-port trajectory.
The cover can include empty tiles. Every nonempty tile commits a
successful trajectory, even if its first trial was rejected.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes.Round
open Scales Split MeasureTheory Function Set OAI.Anderson AndersonAC AndersonAC.S45 Seeds Sweep
open Play.Replacement
open scoped Classical
set_option maxHeartbeats 1400000

variable {P : Law} {d m j : ℕ} {g H C : ℝ} {S : Finset (Torus d m)}
variable [Nonempty ↥S] {B : StageBoxes d m j g H S}
variable {W : Split P (rarity d)} {U : Anchors d m g} {R : B.Round U W C}
variable {h : R.Adapted} (F : Table h) (ω : Sample d m)

def flag (i : B.Used) := ((F i).entry.trial h).rejected ((F i).entry.ready h)

theorem flag_known {i : B.Used} {a : ℕ} (hi : R.job i < a) :
    MeasurableSet[R.memory a] (flag F i) :=
  ((F i).entry.recorded h hi).test _ MeasurableSet.univ

theorem flag_real (x : S) (hx : R.active (Fintype.equivFin ↥S x) = true)
    (hg : ω ∉ flag F (B.atTile x)) :
    outputs F ω x = R.f (seeds x.val ω) := by
  refine ((F _).retry.real _ hg hx).trans ?_
  have he : physicalSite S (Fintype.equivFin ↥S x) = x.val :=
    congrArg Subtype.val (Equiv.symm_apply_apply _ x)
  rw [he]
  rfl

theorem output_bound (x : S) {b : ℝ} (hb : Real.sqrt (level g j m) ≤ b)
    (hf : R.active (Fintype.equivFin ↥S x) = true → |R.f (seeds x.val ω)| ≤ b) :
    |outputs F ω x| ≤ b := by
  apply (F (B.atTile x)).retry.bound _ hb
  have he : physicalSite S (Fintype.equivFin ↥S x) = x.val :=
    congrArg Subtype.val (Equiv.symm_apply_apply _ x)
  rw [he]
  exact hf

def choices (i : Fin B.cover.count) : Tape capacity :=
  if hi : 0 < (B.slots i).card then ((F ⟨i,hi⟩).retry.outcome ω).1 else ω.1

def visits :=
  B.visitList U (fun i => atSite R.scale R.lane (B.anchor U i)) (choices F ω)

theorem committed_pass (hc : Consistent F) (D : SplitSweep ↥S)
    (ht : D.t = level g j m) (hθ : R.θ = D.θ)
    (hm : R.M₀ ω = D.full Finset.univ) (hr : R.r ω = D.r) (hv : outputs F ω = D.ξ) :
    B.Committed W (visits F ω) D C := by
  intro i hi
  let k : B.Used := ⟨i,Finset.card_pos.mpr hi⟩
  let V := F k
  let T := V.entry.trial h
  let Q := Play.Replacement.committed T (V.entry.ready h) rfl ω
  let η := V.retry.outcome ω
  obtain ⟨hp,hp'⟩ := V.retry.success ω
  refine ⟨Q,η,R.scale,univ,hp,MeasurableSet.univ,?_,hp'⟩
  apply match_visit U (fun a => atSite R.scale R.lane (B.anchor U a)) (choices F ω) i Q η ht
  · unfold Q Play.Replacement.committed
    split <;> rfl
  · rw [choices,dif_pos (Finset.card_pos.mpr hi)]
  · unfold Q Play.Replacement.committed
    split <;> exact hθ
  · unfold Q Play.Replacement.committed
    split <;> rfl
  · have hh : Q.M η = V.entry.M ω := by
      unfold Q Play.Replacement.committed η Play.Replacement.outcome
      split <;> rfl
    rw [hh,← hθ,← hm,← hr,← hv]
    exact hc k ω
  · unfold Q Play.Replacement.committed η Play.Replacement.outcome
    split <;> exact hr
  · intro x hx
    have hh : Q.U.order.sites = B.numbered i := by
      unfold Q Play.Replacement.committed
      split <;> rfl
    rw [hh] at hx
    rw [← hv,outputs_tile F k x hx]
    exact V.retry.actual x ω

end Anderson.Scheduling.Schedule.Replay.StageBoxes.Round
