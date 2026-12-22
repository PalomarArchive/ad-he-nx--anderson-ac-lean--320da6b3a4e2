module

public import General.ConcreteContinuationWard

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The physical inverse gives a well-formed sequence of port deletions
for any order without repetitions. The sequence includes skipped slots. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

def jump (x : I) := (D.weight false : ℂ)^2 * ((D.ξ x : ℂ) + D.t * D.ref (x,false))

def chain (σ : ℕ → Option I) (N : ℕ) : S45.Sequence (I × Bool) where
  length := N
  state k := D.live (kept σ k)
  pivot k := (σ k).map (fun i => (i,false))
  scalar k := match σ k with
    | none => 0
    | some i => D.ξ i

namespace Physical
variable {D} {C : ℝ} (h : D.Physical C)
include h

theorem jump_eq (x : I) :
    D.jump x = (Real.sqrt (1-D.θ) : ℂ) * D.ξ x + D.t * (1-(D.θ:ℂ)) * D.r x := by
  have h₄ : (D.weight false : ℂ)^4 = 1 - (D.θ:ℂ) := by
    rw [← Complex.ofReal_pow,h.weight_four]
    simp [share]
  have h₂ : (D.weight false : ℂ)^2 = (Real.sqrt (1-D.θ):ℂ) := by
    rw [← Complex.ofReal_pow,h.weight_two]
    simp [share]
  simp only [jump,ref]
  rw [← h₄, ← h₂]
  ring

theorem erase_eq {R : Finset I} {x : I} (hx : x ∈ R) :
    D.full (R.erase x) = D.full R + Matrix.diagonal (Pi.single x (D.jump x)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hix : i = x
    · subst i
      simp only [full,Matrix.sub_apply,Matrix.add_apply,Matrix.diagonal_apply_eq,
        Pi.single_eq_same,h.jump_eq,cost,stepValue,scale,mass,offset]
      simp [hx]
      ring
    · simp [full,cost,stepValue,scale,mass,offset,hix]
  · simp [full,hij]

theorem denominator {R : Finset I} {x : I} (hx : x ∈ R) :
    1 + D.jump x * (D.full R)⁻¹ x x ≠ 0 :=
  den_ne_zero (h.unit R) _ _ (by rw [← h.erase_eq hx]; exact h.unit _)

theorem step {R : Finset I} {x : I} (hx : x ∈ R) :
    StepRel D.t D.ref (D.live R) (D.live (R.erase x)) (x,false) (D.ξ x) := by
  have hx' : (x,false) ∈ ports R := (mem_ports _ _).mpr (Or.inr hx)
  have he : 1 + ((D.ξ x : ℂ) + D.t * D.ref (x,false)) * (D.live R).g (x,false) (x,false) =
      1 + D.jump x * (D.full R)⁻¹ x x := by
    rw [D.entry hx' hx']
    simp only [jump]
    ring
  refine ⟨hx',ports_erase R x,?_,by rw [he]; exact h.denominator hx⟩
  have hu := (AgentS45.physical_rank_one_proof (D.full R) x (D.jump x) (h.unit R)
    (h.denominator hx)).2
  rw [← h.erase_eq hx] at hu
  have hsub : ports (R.erase x) ⊆ ports R := by
    rw [ports_erase]; exact Finset.erase_subset _ _
  apply Matrix.ext
  intro i j
  by_cases hi : i ∈ ports (R.erase x)
  · by_cases hj : j ∈ ports (R.erase x)
    · rw [D.entry hi hj,hu]
      have hi' : i ∈ (D.live (R.erase x)).live := hi
      have hj' : j ∈ (D.live (R.erase x)).live := hj
      simp only [mask,pad,hi',hj',↓reduceDIte]
      change _ = (D.live R).g i j - ((D.ξ x:ℂ) + D.t * D.ref (x,false)) *
        (D.live R).g i (x,false) * (D.live R).g (x,false) j /
        (1 + ((D.ξ x : ℂ) + D.t * D.ref (x,false)) * (D.live R).g (x,false) (x,false))
      rw [he,D.entry (hsub hi) (hsub hj),D.entry (hsub hi) hx',D.entry hx' (hsub hj)]
      simp only [jump,div_eq_mul_inv]
      ring
    · simp [live,mask,pad,hi,hj]
  · simp [live,mask,pad,hi]

theorem valid_chain {σ : ℕ → Option I} {N : ℕ} (hf : FreshOrder σ N) :
    (D.chain σ N).wellFormed D.t D.ref := by
  refine ⟨fun _ _ => D.masked _,?_⟩
  intro k hk
  dsimp only [chain]
  rw [kept]
  cases he : σ k with
  | none => rfl
  | some i => exact h.step ((mem_kept σ i k).mpr (hf k hk i he))

end Physical
end Anderson.Sweep.SplitSweep
