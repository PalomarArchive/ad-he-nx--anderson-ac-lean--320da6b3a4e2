module

public import General.FinalInput
public import General.FiniteField
public import General.ScaleWindow

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Partial site potentials along a fixed history. A successful ordinary
pass advances the conditional mean, a rolled-back site becomes pending,
and successful removals install the true terminal value. -/
noncomputable section
namespace Anderson
open Scales Split OAI.Anderson

structure Potential (ι : Type) where
  live : Finset ι
  pending : Finset ι
  V : ι → ℝ

namespace Potential
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Law} {p : ℝ} (W : Split P p) (g : ℝ) (x : ι → Input)

structure Tracks (j : ℕ) (s : Potential ι) : Prop where
  subset : s.pending ⊆ s.live
  terminal : ∀ i, i ∉ s.live → s.V i = g * W.sample (x i)
  coupled : ∀ i ∈ s.live, i ∉ s.pending →
    x i ∉ tagged p ∧ s.V i = g * W.reveal.M (j-startDepth g) (x i).2.2

variable {W g x} {j m : ℕ} {s : Potential ι}

/-- A lost tile can retry with arbitrary numerical values. Every affected
live site must then be included in the pending set. -/
def markPending (s : Potential ι) (B : Finset ι) (V' : ι → ℝ) : Potential ι :=
  ⟨s.live,s.pending ∪ (B ∩ s.live),fun i => if i ∈ B ∩ s.live then V' i else s.V i⟩

theorem Tracks.failed (h : Tracks W g x j s) (B : Finset ι) (V' : ι → ℝ) :
    Tracks W g x j (s.markPending B V') := by
  refine ⟨Finset.union_subset h.subset Finset.inter_subset_right,?_,?_⟩
  · intro i hi
    have hu : i ∉ s.live := hi
    simpa [markPending,hu] using h.terminal i hu
  · intro i hi hb
    have hh := Finset.notMem_union.mp hb
    simpa only [markPending,if_neg hh.2] using h.coupled i hi hh.1

def advance (s : Potential ι) (g : ℝ) (j m : ℕ) (ξ : ι → ℝ) : Potential ι :=
  ⟨s.live,s.pending,fun i => if i ∈ s.live then
    s.V i + Real.sqrt (Realization.weight g (height g m) (j-startDepth g)) * ξ i else s.V i⟩

theorem Tracks.advance (h : Tracks W g x j s) (hg : 0 < g) (hj : startDepth g ≤ j)
    (hm : j ≤ m) {ξ : ι → ℝ}
    (hξ : ∀ i ∈ s.live, i ∉ s.pending →
      ξ i = W.reveal.ordinary g (height g m) (j-startDepth g) (x i).2.2) :
    Tracks W g x (j+1) (s.advance g j m ξ) := by
  refine ⟨h.subset,?_,?_⟩
  · intro i hi
    have hu : i ∉ s.live := hi
    simpa [Potential.advance,hu] using h.terminal i hu
  · intro i hi hb
    obtain ⟨ht,hv⟩ := h.coupled i hi hb
    have hu : i ∈ s.live := hi
    have hh : height g m ≤ residual g (j-startDepth g) := by
      rw [height_eq (hj.trans hm)]
      exact residual_antitone g (Nat.sub_le_sub_right hm _)
    refine ⟨ht,?_⟩
    simp only [Potential.advance,if_pos hu,hv,hξ i hu hb,
      show j+1-startDepth g = (j-startDepth g)+1 by omega]
    exact W.reveal.install_ordinary hg _ (by unfold height; positivity) hh _

def complete (s : Potential ι) (B : Finset ι) (v : ι → ℝ) : Potential ι :=
  ⟨s.live \ B,s.pending \ B,fun i => if i ∈ B then v i else s.V i⟩

theorem Tracks.removed (h : Tracks W g x j s) {B : Finset ι} {v : ι → ℝ}
    (hv : ∀ i ∈ B, v i = g * W.sample (x i)) :
    Tracks W g x j (s.complete B v) := by
  refine ⟨Finset.sdiff_subset_sdiff h.subset (Finset.Subset.refl _),?_,?_⟩
  · intro i hi
    by_cases hb : i ∈ B
    · simpa [complete,hb] using hv i hb
    · have hnot : i ∉ s.live := fun hu => hi (Finset.mem_sdiff.mpr ⟨hu,hb⟩)
      simpa [complete,hb] using h.terminal i hnot
  · intro i hi hp
    obtain ⟨hu,hb⟩ := Finset.mem_sdiff.mp hi
    have hn : i ∉ s.pending := fun hmem => hp (Finset.mem_sdiff.mpr ⟨hmem,hb⟩)
    simpa [complete,hb] using h.coupled i hu hn

end Potential
end Anderson
