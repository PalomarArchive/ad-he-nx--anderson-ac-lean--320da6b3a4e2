module

public import General.TileRepair
public import General.TileInformation

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Commit a successful tile, or its measured fallback on rejection.
Every committed trial passes its numerical guards. The original
rejection remains in the history. All ranks and signs of the retry
are deterministic functions of the incoming data.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes.Play
open Scales Split MeasureTheory Function Set OAI.Anderson AndersonAC AndersonAC.S45
open scoped Classical

variable {P : Law} {d m j n : ℕ} {g H C : ℝ} {S : Finset (Torus d m)}
variable [Nonempty ↥S] {B : StageBoxes d m j g H S} {i : Fin B.cover.count}
variable {W : Split P (rarity d)} {T : B.Play i W}

def rejected (T : B.Play i W) (hp : T.Ready C n) :=
  (T.score hp MeasurableSet.univ).crossing

theorem rejected_eq (hp : T.Ready C n) {A : Set (Sample d m)}
    (ha : MeasurableSet[T.history 0] A) : (T.score hp ha).crossing = T.rejected hp := rfl

namespace Replacement
variable {hp : T.Ready C n} {h : T.v = level g j m} (Z : T.Replacement hp h)

def outcome (ω : Sample d m) :=
  if ω ∈ T.rejected hp then Z.draws ω else ω

def committed (T : B.Play i W) (hp : T.Ready C n) (h : T.v = level g j m) (ω : Sample d m) :=
  if ω ∈ T.rejected hp then (T.dummy h).freeze (T.M ω) (T.r ω) else T

theorem prepared (ω : Sample d m) : (committed T hp h ω).Ready C n := by
  unfold committed
  split
  · exact (hp.dummy h).freeze _ _
  · exact hp

theorem success (ω : Sample d m) :
    ∃ hp' : (committed T hp h ω).Ready C n,
      Z.outcome ω ∉ (committed T hp h ω).rejected hp' := by
  unfold committed outcome
  by_cases hw : ω ∈ T.rejected hp
  · rw [if_pos hw,if_pos hw]
    exact ⟨_,Z.passed ω⟩
  · rw [if_neg hw,if_neg hw]
    exact ⟨hp,hw⟩

def value (x : Numbers S) (ω : Sample d m) : ℝ :=
  if ω ∈ T.rejected hp then sign (T.aux x) T.v (Z.draws ω)
  else T.U.value T.active T.f T.v x ω

theorem actual (x : Numbers S) (ω : Sample d m) :
    let L := committed T hp h ω
    L.U.value L.active L.f L.v x (Z.outcome ω) = Z.value x ω := by
  dsimp only [committed,outcome,value]
  split <;> rfl

theorem real (x : Numbers S) {ω : Sample d m} (hh : ω ∉ T.rejected hp)
    (hx : T.active x = true) :
    Z.value x ω = T.f (seeds (physicalSite S x) ω) := by
  rw [value,if_neg hh,Ports.value,if_pos hx]
  rfl

theorem bound (x : Numbers S) {ω : Sample d m} {b : ℝ}
    (hb : Real.sqrt T.v ≤ b)
    (hf : T.active x = true → |T.f (seeds (physicalSite S x) ω)| ≤ b) :
    |Z.value x ω| ≤ b := by
  have hh (η : Sample d m) : |sign (T.aux x) T.v η| ≤ b := by
    unfold sign
    split <;> simpa only [abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)] using hb
  rw [value]
  split
  · exact hh _
  · rw [Ports.value]
    split
    · exact hf (by assumption)
    · exact hh _

variable {l : ℕ} {R : Torus d m → ℕ → Prop}

theorem output (hr : T.Recorded l R) {x : Numbers S} (hx : x ∈ T.U.order.sites) :
    Measurable[info g l R] (Z.value x) := by
  let : MeasurableSpace (Sample d m) := info g l R
  apply Measurable.ite (hr.test hp MeasurableSet.univ) _ (hr.value hx)
  exact (measurable_from_top (f := sign (ι := Torus d m) (T.aux x) T.v)).comp
    (Z.draws_known hr.matrix hr.diagonal)

theorem rank (hr : T.Recorded l R) (k : ℕ) :
    Measurable[info g l R] fun ω => (Z.outcome ω).1 (T.U.order.index k) := by
  let : MeasurableSpace (Sample d m) := info g l R
  have he (ω : Sample d m) : (Z.outcome ω).1 (T.U.order.index k) =
      if ω ∈ T.rejected hp then (Z.draws ω).1 (T.U.order.index k) else ω.1 (T.U.order.index k) := by
    unfold outcome
    split <;> rfl
  simp only [he]
  refine Measurable.ite (hr.test hp MeasurableSet.univ) ?_ (hr.rank k)
  exact (measurable_from_top (f := fun η : Sample d m => η.1 (T.U.order.index k))).comp
    (Z.draws_known hr.matrix hr.diagonal)

end Replacement
end Anderson.Scheduling.Schedule.Replay.StageBoxes.Play
