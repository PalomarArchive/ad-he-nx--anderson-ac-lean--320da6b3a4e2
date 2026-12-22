module

public import General.CoupledState

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Completing a core installs the true point values. Clearing an
exterior or running the last sweep instead uses the conditional
residual, which gives the same values. -/
noncomputable section
namespace Anderson.Potential
open Scales Split OAI.Anderson

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Law} {p : ℝ} (W : Split P p)
variable (g : ℝ) (x : ι → Input) (j : ℕ) (s : Potential ι)

def clearValues (core : Finset ι) (i : ι) :=
  if i ∈ core then g * W.sample (x i)
  else s.V i + W.reveal.clearing g (j-startDepth g) (x i).2.2

def lastValues (i : ι) :=
  if i ∈ s.live then s.V i + Real.sqrt (1/2) * W.last g (j-startDepth g) (x i).2.2
  else s.V i

variable {W g x j s}

theorem Tracks.cleared (h : Tracks W g x j s) {core exterior : Finset ι}
    (he : exterior ⊆ s.live \ s.pending) :
    Tracks W g x j (s.complete (core ∪ exterior) (clearValues W g x j s core)) := by
  apply h.removed
  intro i hi
  by_cases hc : i ∈ core
  · simp [clearValues,hc]
  have hx := he ((Finset.mem_union.mp hi).resolve_left hc)
  obtain ⟨hl,hp⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hu,hv⟩ := h.coupled i hl hp
  rw [clearValues,if_neg hc,hv,W.reveal.install_clearing]
  simp [Split.sample,hu]

theorem Tracks.last (h : Tracks W g x j s) (hp : s.pending = ∅) :
    lastValues W g x j s = fun i => g * W.sample (x i) := by
  funext i
  by_cases hl : i ∈ s.live
  · obtain ⟨hu,hv⟩ := h.coupled i hl (by simp [hp])
    rw [lastValues,if_pos hl,hv,W.install_last _ _ _ hu]
  · rw [lastValues,if_neg hl,h.terminal i hl]

def grid {d m : ℕ} (V : Torus d m → ℝ) : Matrix (Torus d m) (Torus d m) ℂ :=
  fun i k => -(∑ a : Fin d, ((if k = i + torusBasisVector a then (1:ℂ) else 0) +
    (if k = i - torusBasisVector a then (1:ℂ) else 0))) +
    if i = k then (V i : ℂ) else 0

theorem final_grid {α : Type} {d m : ℕ} {ω : Experiment α (Torus d m)}
    {s : Potential (Torus d m)} (h : Tracks W g ω.2 m s) (hp : s.pending = ∅) :
    grid (lastValues W g ω.2 m s) = W.physical d m g ω := by
  rw [h.last hp]
  rfl

end Anderson.Potential
