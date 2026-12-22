module

public import General.Before
public import General.LogBound

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Selection from a finite family of possible queries. A decision is
made in the retained history. Each decision event may use all the history
allowed by the chosen query. -/
noncomputable section
namespace Anderson.Split
open MeasureTheory Set Seeds Filter
open scoped ENNReal Classical

variable {α ι J : Type} [MeasurableSpace α] [DecidableEq ι]

structure Decision (α ι J : Type) [MeasurableSpace α] [DecidableEq ι] where
  history : MeasurableSpace (Experiment α ι)
  le : history ≤ (Prod.instMeasurableSpace : MeasurableSpace (Experiment α ι))
  pick : Experiment α ι → J
  site : J → ι
  depth : J → ℕ
  known : ∀ j, MeasurableSet[history] {ω | pick ω = j}
  fresh : ∀ j (A : Set (Experiment α ι)), MeasurableSet[history] A →
    Before (site j) (depth j) (A ∩ {ω | pick ω = j})

namespace Decision
variable (D : Decision α ι J)
variable {P : Law} {p : ℝ} (W : Split P p)
variable (Q : Measure α) [IsProbabilityMeasure Q] [Fintype ι] [Fintype J]

def read (f : J → Stream → ℝ) (ω : Experiment α ι) :=
  f (D.pick ω) (seeds (D.site (D.pick ω)) ω)

theorem read_integrable {f : J → Stream → ℝ} (hf : ∀ j, Integrable (f j) streamLaw) :
    Integrable (D.read f) (W.random Q ι) := by
  let g (j : J) := {ω | D.pick ω = j}.indicator (fun ω => f j (seeds (D.site j) ω))
  have he : D.read f = fun ω => ∑ j, g j ω := by
    funext ω
    rw [Finset.sum_eq_single (D.pick ω)]
    · simp [read,g]
    · intro j _ hj
      simp [g,Ne.symm hj]
    · simp
  rw [he]
  refine integrable_finsetSum _ (fun j _ => ?_)
  exact ((W.seeds_preserve Q (D.site j)).integrable_comp_of_integrable (hf j)).indicator
    (D.le _ (D.known j))

theorem conditional_read {f : J → Stream → ℝ} (hf : ∀ j, Integrable (f j) streamLaw)
    {c : ℝ} (hc : ∀ j, streamLaw[f j | past (D.depth j)] =ᵐ[streamLaw] fun _ => c) :
    (W.random Q ι)[D.read f | D.history] =ᵐ[W.random Q ι] fun _ => c := by
  have hi := D.read_integrable W Q hf
  refine (ae_eq_condExp_of_forall_setIntegral_eq D.le hi
    (fun _ _ _ => (integrable_const c).integrableOn) ?_ aestronglyMeasurable_const).symm
  intro A hA _
  let E (j : J) := A ∩ {ω | D.pick ω = j}
  have hm (j : J) : MeasurableSet (E j) := (D.fresh j A hA).1
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply disjoint_left.mpr
    intro ω hω hω'
    exact hij ((show D.pick ω = i from hω.2).symm.trans hω'.2)
  have he : A = ⋃ j, E j := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩
  rw [he, integral_iUnion_fintype hm hd (fun _ => (integrable_const c).integrableOn),
    integral_iUnion_fintype hm hd (fun _ => hi.integrableOn)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hEq : EqOn (D.read f) (fun ω => f j (seeds (D.site j) ω)) (E j) := by
    intro ω hω
    unfold read
    rw [show D.pick ω = j from hω.2]
  rw [setIntegral_congr_fun (hm j) hEq]
  exact (W.retained Q (D.fresh j A hA) (hf j) (hc j)).symm

theorem conditional_pair {f : J → Stream → ℝ} {v : ℝ}
    (h : ∀ j, CenteredAt (D.depth j) (f j) v) :
    (W.random Q ι)[D.read f | D.history] =ᵐ[W.random Q ι] (fun _ => (0 : ℝ)) ∧
    (W.random Q ι)[fun ω => (D.read f ω)^2 | D.history] =ᵐ[W.random Q ι] fun _ => v :=
  ⟨D.conditional_read W Q (fun j => (h j).integrable) (fun j => (h j).mean),
   D.conditional_read W Q (f := fun j u => (f j u)^2)
      (fun j => (h j).square) (fun j => (h j).variance)⟩

end Decision
end Anderson.Split
