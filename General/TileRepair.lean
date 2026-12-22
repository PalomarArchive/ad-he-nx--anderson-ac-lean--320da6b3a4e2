module

public import General.ConcreteLayoutFreeze
public import General.Repair

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Ordinary sign retries with the physical matrix and diagonal held fixed.
The replacement is chosen as a Borel function on pairs of matrices and
diagonals. It can therefore be used on each branch of every ordinary
stage, even when the discarded trial has consumed its whole order.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes.Play
open Scales Split MeasureTheory Function Set OAI.Anderson AndersonAC AndersonAC.S45
open scoped Classical

variable {P : Law} {d m j n : ℕ} {g H C : ℝ} {S : Finset (Torus d m)}
variable [Nonempty ↥S] {B : StageBoxes d m j g H S} {i : Fin B.cover.count}
variable {W : Split P (rarity d)} (T : B.Play i W)

abbrev InputData (S : Finset (Torus d m)) := CMat ↥S × (↥S → ℂ)

/-- Set the input switches to auxiliary signs and reset to a constant
entry denominator. The old tape and its exposed values are not reused. -/
def dummy (h : T.v = level g j m) : B.Play i W :=
  { T with
    active := fun _ => false
    variance := fun _ _ => h
    M := fun _ => 0
    r := fun _ _ => 0
    matrix_known := measurable_const
    reference_known := measurable_const }

theorem Ready.dummy {T : B.Play i W} (hp : T.Ready C n) (h : T.v = level g j m) :
    (T.dummy h).Ready C n :=
  ⟨hp.start,hp.stop,hp.rate,hp.room,hp.positive⟩

structure Replacement (hp : T.Ready C n) (h : T.v = level g j m) where
  tape : ℕ → Sample d m
  index : InputData S → ℕ
  known : Measurable index
  pass : ∀ a : InputData S,
    tape (index a) ∉ (((T.dummy h).freeze a.1 a.2).score
      ((hp.dummy h).freeze a.1 a.2) MeasurableSet.univ).crossing

theorem repair (hc : CanRepair W (2*d) g C) (hp : T.Ready C n) (h : T.v = level g j m) :
    Nonempty (T.Replacement hp h) := by
  let L := T.dummy h
  let F (a : InputData S) := ((L.freeze a.1 a.2).score
    ((hp.dummy h).freeze a.1 a.2) MeasurableSet.univ).crossing
  have hm (ω : Sample d m) : MeasurableSet {a | ω ∈ F a} :=
    L.frozen_crossing (hp.dummy h) measurable_fst measurable_snd ω
  have he (a : InputData S) (ω τ : Sample d m) (he : L.code ω = L.code τ) :
      ω ∈ F a ↔ τ ∈ F a :=
    (L.freeze a.1 a.2).retry_iff ((hp.dummy h).freeze a.1 a.2) MeasurableSet.univ
      rfl rfl (fun _ _ => rfl) he
  obtain ⟨z,I,hI,hgood⟩ := Repair.select L.code (fun a ω => ω ∈ F a) hm he
    (fun a => hc m n ((L.freeze a.1 a.2).score
      ((hp.dummy h).freeze a.1 a.2) MeasurableSet.univ))
  exact ⟨⟨z,I,hI,hgood⟩⟩

namespace Replacement

variable {T} {hp : T.Ready C n} {h : T.v = level g j m} (Z : T.Replacement hp h)

def draws (ω : Sample d m) := Z.tape (Z.index (T.M ω,T.r ω))

theorem draws_known {M : MeasurableSpace (Sample d m)}
    (hm : Measurable[M] T.M) (hr : Measurable[M] T.r) :
    @Measurable _ _ M ⊤ Z.draws :=
  (@measurable_of_countable _ _ _ ⊤ _ _ Z.tape).comp (Z.known.comp (hm.prodMk hr))

theorem passed (ω : Sample d m) :
    Z.draws ω ∉ (((T.dummy h).freeze (T.M ω) (T.r ω)).score
      ((hp.dummy h).freeze (T.M ω) (T.r ω)) MeasurableSet.univ).crossing :=
  Z.pass (T.M ω,T.r ω)

end Replacement
end Anderson.Scheduling.Schedule.Replay.StageBoxes.Play
