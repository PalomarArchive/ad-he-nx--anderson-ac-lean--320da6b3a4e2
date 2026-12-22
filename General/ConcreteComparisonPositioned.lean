module

public import General.ConcreteComparisonAdapted
public import General.ConcreteComparisonAmbient
public import General.ConcreteTracePosition

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Any fixed diagonal on the positioned physical block agrees on all
live sites with the measurable representative. This includes the last
sweep, with its factor-two terminal damping. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep AndersonAC S78

variable {d m n₀ j : ℕ} {u cP CP cL CL C₀ E t K : ℝ}
  {p : Potential (Torus d m)} {s : Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem agrees (ht : 0 < t) (hK : 0 < K) (hp : Positioned p E t s r)
    (hf : ∀ i ∈ s.active, s.g i i = r i ∧ 1/K ≤ (r i).im) :
    ∀ i ∈ p.live, canonical E t K p i = r i := by
  let V := Potential.grid p.V - (E : ℂ) • 1
  let a := fun i : s.active => r i.val
  have hh : Solves (SolS78.activeSchur V s.active) t K a := by
    unfold V
    rw [← hp.matrix]
    refine ⟨fun i j => hp.damped.1 i.val j.val,?_⟩
    intro i
    refine ⟨(hf i.val i.property).2,?_⟩
    rw [← frozen_block hp.damped]
    exact (hf i.val i.property).1
  unfold canonical
  rw [← hp.active]
  intro i hi
  rw [padded,dite_eq_left hi,selected]
  exact congrFun (reference_eq ht hK hh) ⟨i,hi⟩

theorem canonical_eq (ht : 0 < t) (hK : 0 < K) (hlo : 1/K ≤ cP)
    (hp : Positioned p E t s r)
    (hb : InitialBounds d m n₀ j u cP CP cL CL C₀ s r) :
    ∀ i ∈ p.live, canonical E t K p i = r i :=
  agrees ht hK hp fun i hi => ⟨(hb.1 i hi).1,hlo.trans (hb.1 i hi).2.1⟩

theorem canonical_restrict (ht : 0 < t) (hK : 0 < K) (hlo : 1/K ≤ cP)
    (hp : Positioned p E t s r)
    (hb : InitialBounds d m n₀ j u cP CP cL CL C₀ s r) :
    (fun i : p.live => canonical E t K p i.val) = (fun i : p.live => r i.val) :=
  funext fun i => canonical_eq ht hK hlo hp hb i.val i.property

theorem canonical_stage (ht : 0 < t) (hK : 0 < K) (hlo : 1/K ≤ cP)
    (hp : Positioned p E t s r)
    (hb : StageBounds d m n₀ j u cP CP cL CL C₀ s r) :
    ∀ i ∈ p.live, canonical E t K p i = r i :=
  agrees ht hK hp fun i hi => ⟨(hb.1 i hi).1,hlo.trans (hb.1 i hi).2.1⟩

end Anderson.Scheduling.Recenter
