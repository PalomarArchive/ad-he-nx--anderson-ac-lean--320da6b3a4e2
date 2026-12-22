module

public import General.ConcreteComparisonPositioned

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Replacing an ambient reference by its measurable representative
preserves the full endpoint bounds. Off the active set no value of the
reference enters either the diagonal equation or its charge form. -/
noncomputable section
namespace Anderson.Scheduling.Recenter
open Sweep AndersonAC S78

variable {d m n₀ j : ℕ} {u cP CP cL CL C₀ E t K : ℝ}
  {p : Potential (Torus d m)} {s : Endpoint (Torus d m)} {r z : Torus d m → ℂ}

theorem endpoint_congr (h : ∀ i ∈ s.active, z i = r i) (t : ℝ) :
    endpointEnergy s z t = endpointEnergy s r t := by
  funext f
  unfold endpointEnergy wardEnergy
  refine congrArg ((1/2:ℝ) * ·) (Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => ?_)
  dsimp only
  rw [h i hi, h j hj]

theorem damped_congr (h : ∀ i ∈ s.active, z i = r i) (hp : IsDampedEndpoint s r t) :
    IsDampedEndpoint s z t := by
  have he : (fun i : s.active => z i.val) = (fun i : s.active => r i.val) :=
    funext fun i => h i.val i.property
  unfold IsDampedEndpoint
  rw [he]
  exact hp

theorem initial_congr (h : ∀ i ∈ s.active, z i = r i)
    (hb : InitialBounds d m n₀ j u cP CP cL CL C₀ s r) :
    InitialBounds d m n₀ j u cP CP cL CL C₀ s z := by
  have he (y : Torus d m → ℝ) : (∑ i ∈ s.active, y i ^ 2 / (z i).im ^ 2) =
      ∑ i ∈ s.active, y i ^ 2 / (r i).im ^ 2 := by
    exact Finset.sum_congr rfl fun i hi => by rw [h i hi]
  unfold InitialBounds
  dsimp only
  rw [endpoint_congr h]
  refine ⟨?_,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2.1,?_⟩
  · intro i hi
    rw [h i hi]
    exact hb.1 i hi
  · intro y hy
    rw [he]
    exact hb.2.2.2.2.2.2 y hy

theorem canonical_position (ht : 0 < t) (hK : 0 < K) (hlo : 1/K ≤ cP)
    (hp : Positioned p E t s r)
    (hb : InitialBounds d m n₀ j u cP CP cL CL C₀ s r) :
    Positioned p E t s (canonical E t K p) ∧
    InitialBounds d m n₀ j u cP CP cL CL C₀ s (canonical E t K p) := by
  have hh : ∀ i ∈ s.active, canonical E t K p i = r i := by
    rw [hp.active]
    exact canonical_eq ht hK hlo hp hb
  exact ⟨⟨hp.active,hp.matrix,damped_congr hh hp.damped⟩,initial_congr hh hb⟩

end Anderson.Scheduling.Recenter
