module

public import General.ConcreteDecayLane
public import General.ConcreteDecaySchur
public import General.ConcreteContinuationPackage
public import General.ConcreteContinuationOrdinary

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Physical potentials and matrices along the compacted clearing lane.
A live site retains its incoming value until its group commits. A
terminal site has its actual value, including at the first state. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT Sweep
open scoped Classical

structure Route (d m : ℕ) where
  lane : Lane d m
  incoming : Potential (Torus d m)
  outgoing : Potential (Torus d m)
  actual : Torus d m → ℝ
  before_live : lane.L = incoming.live
  after_live : lane.active (Fin.last lane.length) = outgoing.live
  before_true : ∀ i, i ∉ incoming.live → incoming.V i = actual i
  after_true : ∀ i, i ∉ outgoing.live → outgoing.V i = actual i
  retain : ∀ i ∈ outgoing.live, incoming.V i = outgoing.V i

namespace Route
variable {d m : ℕ} (X : Route d m) {E t cP : ℝ} {r : Torus d m → ℂ}
  {sw : Endpoint (Torus d m)}

def phase (a : Fin (X.lane.length+1)) : Potential (Torus d m) where
  live := X.lane.active a
  pending := X.lane.A ∩ X.lane.active a
  V i := if i ∈ X.lane.active a then X.incoming.V i else X.actual i

theorem first_live : (X.phase 0).live = X.incoming.live := X.lane.first.trans X.before_live

theorem first_values : (X.phase 0).V = X.incoming.V := by
  ext i
  simp only [phase,X.lane.first,X.before_live]
  split
  · rfl
  · exact (X.before_true i (by assumption)).symm

theorem last_values : (X.phase (Fin.last X.lane.length)).V = X.outgoing.V := by
  ext i
  simp only [phase,X.after_live]
  split
  · exact X.retain i (by assumption)
  · exact (X.after_true i (by assumption)).symm

theorem subset (a : Fin X.lane.length) : (X.phase a.succ).live ⊆ (X.phase a.castSucc).live :=
  X.lane.nested a

theorem unchanged (a : Fin X.lane.length) (i : Torus d m)
    (hi : i ∉ (X.phase a.castSucc).live \ (X.phase a.succ).live) :
    (X.phase a.castSucc).V i = (X.phase a.succ).V i := by
  have he : i ∈ X.lane.active a.castSucc ↔ i ∈ X.lane.active a.succ :=
    ⟨fun h => Classical.byContradiction fun h' => hi (Finset.mem_sdiff.mpr ⟨h,h'⟩),
      fun h => X.lane.nested a h⟩
  simp [phase,he]

theorem changed (a : Fin X.lane.length) (i : Torus d m) (hi : i ∈ X.lane.change a) :
    (X.phase a.castSucc).V i = X.incoming.V i ∧ (X.phase a.succ).V i = X.actual i := by
  rw [← X.lane.diff a] at hi
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hi
  simp [phase,h,h']

theorem terminal_unit (h : S9.allPrincipalInvertible (Potential.grid X.actual) E)
    (a : Fin (X.lane.length+1)) : IsUnit (terminalMatrix (X.phase a) E).det := by
  have he : terminalMatrix (X.phase a) E =
      (Potential.grid X.actual - (E:ℂ) • 1).submatrix
        (fun i : {i // i ∉ (X.phase a).live} => i.val)
        (fun i : {i // i ∉ (X.phase a).live} => i.val) := by
    ext i j
    have hi : i.val ∉ X.lane.active a := i.property
    change shiftedGrid (X.phase a) E i.val j.val = (Potential.grid X.actual - (E:ℂ) • 1) i.val j.val
    simp only [shiftedGrid,Matrix.sub_apply,
      Potential.grid,phase,ite_eq_right hi]
  rw [he]
  exact complement_unit h _

def state (E t : ℝ) (r : Torus d m → ℂ) (sw : Endpoint (Torus d m))
    (a : Fin (X.lane.length+1)) : Endpoint (Torus d m) :=
  if a = 0 then sw else
    packed (shiftedGrid (X.phase a) E) (X.phase a).live r t

theorem state_first : X.state E t r sw 0 = sw := by simp [state]

theorem positioned (h : Positioned X.incoming E t sw r)
    (ht : 0 < t) (hcP : 0 < cP) (hr : ∀ i, cP ≤ (r i).im) (a : Fin (X.lane.length+1)) :
    Positioned (X.phase a) E t (X.state E t r sw a) r := by
  rw [state]
  split
  · rename_i he
    subst a
    refine ⟨h.active.trans X.first_live.symm,?_,h.damped⟩
    rw [X.first_values]
    exact h.matrix
  have hsym := (grid_symm (X.phase a).V).sub (Matrix.isSymm_one.smul (E:ℂ))
  have hherm : (shiftedGrid (X.phase a) E).IsHermitian :=
    (grid_hermitian (X.phase a).V).sub (by simp [Matrix.IsHermitian])
  exact ⟨rfl,final_block _ _,packed_damped ht hcP hsym hherm (fun i _ => hr i)⟩

theorem positioned_last (h : Positioned X.incoming E t sw r)
    (ht : 0 < t) (hcP : 0 < cP) (hr : ∀ i, cP ≤ (r i).im) :
    Positioned X.outgoing E t (X.state E t r sw (Fin.last X.lane.length)) r := by
  have hp := X.positioned h ht hcP hr (Fin.last X.lane.length)
  refine ⟨hp.active.trans X.after_live,?_,hp.damped⟩
  rw [← X.last_values]
  exact hp.matrix

end Route
end Anderson.Scheduling.Schedule.Replay.Metric
