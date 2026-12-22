module

public import General.Frontier

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial comparison is a deterministic calculation. The site potential
cancels identically from the full initial matrix, before any deletion. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep AndersonAC OAI.Anderson AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {P : Law} {d m : ℕ} {g H C E A p : ℝ} {r : ℂ} {W : Split P (rarity d)}
  {ω : Sample d m} {D : Data (Torus d m)}

def freeState (d m : ℕ) (g E : ℝ) (r : ℂ) : S45.State (Torus d m) :=
  ⟨(homogeneous d m E (initial g m) r)⁻¹,fun _ => r⟩

theorem PhysicalData.free (h : PhysicalData (g := g) (A := A) W E r p ω D) :
    D.initialState = freeState d m g E r := by
  obtain ⟨hB,hr,ht,hv,_⟩ := h
  have he : D.full Finset.univ = D.B - Matrix.diagonal D.cost := by
    simp [Data.full,Sweep.matrix]
  have hi : D.initialState.g = (freeState d m g E r).g := by
    rw [D.initial_full,← he,W.initial_matrix ω D hB hv hr,ht]
    rfl
  have hh : D.initialState.r = (freeState d m g E r).r := hr
  exact congrArg₂ S45.State.mk hi hh

def FreeComparison (G : PortCover d m g H C) (E : ℝ) (r : ℂ) :=
  formComparable (qform ((freeState d m g E r).D (initial g m)))
    (spatialEnergy id (initial g m ^ 2) G.boxes.energy) H

theorem PhysicalData.comparison (h : PhysicalData (g := g) (A := A) W E r p ω D)
    (G : PortCover d m g H C) : G.Comparable D ↔ FreeComparison G E r := by
  unfold PortCover.Comparable FreeComparison
  rw [h.free,h.2.2.1,G.id_site]

theorem PhysicalData.reference (h : PhysicalData (g := g) (A := A) W E r p ω D) :
    ‖r‖ ≤ A ∧ 1/A ≤ r.im ∧
    IsUnit (homogeneous d m E (initial g m) r) ∧
    (∀ i, (freeState d m g E r).g i i = r) ∧
    ‖(freeState d m g E r).K (initial g m)‖ ≤ 1/3 := by
  have hf := h.free
  obtain ⟨hB,hr,ht,hv,_,hi⟩ := h
  have hb := hi.broad 0
  rw [hr] at hb
  have he := W.initial_matrix ω D hB hv hr
  rw [ht] at he
  refine ⟨hb.1,hb.2,he ▸ D.unit Finset.univ,?_,?_⟩
  · intro i
    have hh := hi.ready.1 i
    rw [D.live_entry (Finset.mem_univ _) (Finset.mem_univ _),he,hr] at hh
    exact hh
  · rw [← hf,← ht]
    exact hi.contraction

end Anderson.Scheduling
