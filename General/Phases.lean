module

public import General.FirstState

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A finite sequence of site operations. The tentative value used
at a failed ordinary tile may be changed by later successful retries.
Only the surviving, never-failed sites must use their ordinary read. -/
noncomputable section
namespace Anderson.Potential
open Scales Split OAI.Anderson

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Law} {p : ℝ} (W : Split P p)
variable (g : ℝ) (x : ι → Input) (j m : ℕ)

inductive Clearings : Potential ι → Potential ι → Prop where
  | none (s : Potential ι) : Clearings s s
  | rollback {s t : Potential ι} (h : Clearings s t) (B : Finset ι) :
      Clearings s (t.markPending B t.V)
  | commit {s t : Potential ι} (h : Clearings s t) (core exterior : Finset ι)
      (he : exterior ⊆ t.live \ t.pending) :
      Clearings s (t.complete (core ∪ exterior) (clearValues W g x j t core))

structure Phase (s t : Potential ι) where
  lost : Finset ι
  ξ : ι → ℝ
  actual : ∀ i ∈ s.live, i ∉ s.pending → i ∉ lost →
    ξ i = W.reveal.ordinary g (height g m) (j-startDepth g) (x i).2.2
  clear : Clearings W g x (j+1) ((s.markPending lost s.V).advance g j m ξ) t

variable {W g x j m} {s t : Potential ι}

theorem Clearings.tracks (h : Clearings W g x j s t) (hs : Tracks W g x j s) :
    Tracks W g x j t := by
  induction h with
  | none => exact hs
  | rollback _ B ih => exact ih.failed _ _
  | commit _ core exterior he ih => exact ih.cleared he

theorem Phase.tracks (h : Phase W g x j m s t) (hs : Tracks W g x j s)
    (hg : 0 < g) (hj : startDepth g ≤ j) (hm : j ≤ m) : Tracks W g x (j+1) t := by
  apply h.clear.tracks
  apply (hs.failed h.lost s.V).advance hg hj hm
  intro i hi hp
  have hh := Finset.notMem_union.mp hp
  exact h.actual i hi hh.1 (fun hl => hh.2 (Finset.mem_inter.mpr ⟨hl,hi⟩))

end Anderson.Potential

namespace Anderson.Scheduling
open Split Scales Potential OAI.Anderson

variable {d m : ℕ} {P : Law} {g H : ℝ} (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j H) (ω : Sample d m)

theorem tracked_history (hg : 0 < g) (hm : startDepth g ≤ m)
    (S : ℕ → Potential (Torus d m)) (hstart : S (startDepth g) = firstState T ω)
    (hc : ∀ j, startDepth g ≤ j → j < m → Nonempty (Phase W g ω.2 j m (S j) (S (j+1)))) :
    ∀ j, startDepth g ≤ j → j ≤ m → Tracks W g ω.2 j (S j) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    rw [hstart]
    exact first_tracks T ω W hm
  | succ j hj ih =>
    intro hj'
    obtain ⟨h⟩ := hc j hj hj'
    exact h.tracks (ih (by omega)) hg hj (by omega)

end Anderson.Scheduling
