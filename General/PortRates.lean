module

public import General.ChannelRates

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Running slots are numbered in the ambient set. The current matrix
is indexed by live ports. Only the remaining slot labels have to be
represented, so no inverse is required on deleted labels. -/
noncomputable section
namespace AndersonAC.Monitor
open MeasureTheory S45 Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι κ : Type} [DecidableEq κ] {D : ℕ} {kind : MonitorKind}
variable {t v U C : ℝ} {S : Finset κ} {R : Finset ι}

theorem Rates.relabel {f : κ → ℝ → CMat (Fin D)}
    (h : Rates S t v U C kind f) (e : ι → κ) (r : κ → ι)
    (hs : R.image e = S) (hr : ∀ i ∈ R, r (e i) = i)
    (g : ι → ℝ → CMat (Fin D)) (he : ∀ i ∈ R, ∀ z, g i z = f (e i) z) :
    Rates R t v U C kind g := by
  subst S
  have hinj : InjOn e (R : Set ι) := fun i hi j hj h => by rw [← hr i hi, h, hr j hj]
  constructor
  · intro ρ hp hm
    have hm' : ∀ i ∈ R.image e, MomentLaw (ρ (r i)) v U id := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      rw [hr j hj]
      exact hm j hj
    have hh := h.mean (fun i => ρ (r i)) (fun _ => hp _) hm'
    rw [Finset.sum_image hinj] at hh
    refine le_trans (le_of_eq (congrArg norm ?_)) hh
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hr i hi,funext (he i hi)]
  · intro z hz
    have hz' : ∀ i ∈ R.image e, |z (r i)| ≤ U * Real.sqrt v := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      rw [hr j hj]
      exact hz j hj
    have hh := h.stack (fun i => z (r i)) hz'
    rw [Finset.sum_image hinj] at hh
    refine le_trans (le_of_eq ?_) hh
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hr i hi,he i hi]
  · intro i hi z hz
    rw [he i hi]
    exact h.jump _ (Finset.mem_image_of_mem e hi) z hz


/-- Untagged slots can be skipped even when all labels participate
in the permutation, since the score is identically zero there. -/
theorem Rates.add_skips {A : Finset ι} {f : ι → ℝ → CMat (Fin D)}
    (hnonneg : 0 ≤ C * monitorJump t kind) (hs : A ⊆ R) (hz : ∀ i ∈ R, i ∉ A → ∀ z, f i z = 0)
    (h : Rates A t v U C kind f) : Rates R t v U C kind f := by
  constructor
  · intro ρ hp hm
    have hh := h.mean ρ hp (fun i hi => hm i (hs hi))
    have he : (∑ i ∈ A, ∫ z, f i z ∂ρ i) = ∑ i ∈ R, ∫ z, f i z ∂ρ i :=
      Finset.sum_subset hs (fun i hi ha => by simp [hz i hi ha])
    rwa [← he]
  · intro z hv
    have hh := h.stack z (fun i hi => hv i (hs hi))
    have he : (∑ i ∈ A, (f i (z i))^2) = ∑ i ∈ R, (f i (z i))^2 :=
      Finset.sum_subset hs (fun i hi ha => by simp [hz i hi ha])
    rwa [← he]
  · intro i hi z hv
    by_cases ha : i ∈ A
    · exact h.jump i ha z hv
    · rw [hz i hi ha,norm_zero]
      exact hnonneg

end AndersonAC.Monitor
