module

public import General.Path

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional integration on the finite measurable partition by posterior states.
No conditioning on a single point of the seed stream is needed. -/
noncomputable section
namespace Anderson.Posterior.Walk
open MeasureTheory Set Pruning Seeds Filter Topology
open scoped ENNReal

variable {P : Law} {root : Cell} (s : Node P root 0)

theorem by_state (n : ℕ) {f g : Stream → ℝ}
    (hf : Integrable f streamLaw) (hg : Integrable g streamLaw)
    (h : ∀ (r : Node P root n) (E : Set Stream), MeasurableSet[past n] E →
      (∀ u ∈ E, path s n u = r) → (∫ u in E, f u ∂streamLaw) = ∫ u in E, g u ∂streamLaw)
    (A : Set Stream) (hA : MeasurableSet[past n] A) :
    (∫ u in A, f u ∂streamLaw) = ∫ u in A, g u ∂streamLaw := by
  letI : Fintype (range (path s n)) := (reachable s n).fintype
  let E (r : range (path s n)) := A ∩ (path s n ⁻¹' {r.val})
  have hm (r) : MeasurableSet[past n] (E r) := hA.inter (adapted s n _)
  have he (r) : MeasurableSet (E r) := past_le n _ (hm r)
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply disjoint_left.mpr
    intro u hi hj
    exact hij (Subtype.ext ((show path s n u = i.val from hi.2).symm.trans hj.2))
  have hu : A = ⋃ r, E r := by
    ext u
    rw [mem_iUnion]
    exact ⟨fun ha => ⟨⟨path s n u,mem_range_self u⟩,ha,rfl⟩,fun ⟨_,ha,_⟩ => ha⟩
  rw [hu, integral_iUnion_fintype he hd (fun _ => hf.integrableOn),
    integral_iUnion_fintype he hd (fun _ => hg.integrableOn)]
  exact Finset.sum_congr rfl fun r _ => h _ _ (hm r) (fun _ h' => h'.2)

theorem branch_integral {n : ℕ} (r : Node P root n) (E : Set Stream)
    (hm : MeasurableSet[past n] E) (he : ∀ u ∈ E, path s n u = r)
    {f : Stream → ℝ} (hf : Integrable f streamLaw)
    (g : Node P root (n+1) → ℝ) (hg : ∀ u ∈ E, f u = g (path s (n+1) u)) :
    (∫ u in E, f u ∂streamLaw) = streamLaw.real E * ∑ i, r.prob i * g (r.after i) := by
  let B (i : r.Choice) := E ∩ {u : Stream | r.selector.select (u n) = i}
  have hb (i) : MeasurableSet (B i) :=
    (past_le n _ hm).inter ((r.selector.measurable i).preimage (measurable_pi_apply n))
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    apply disjoint_left.mpr
    intro u hi hj
    exact hij ((show r.selector.select (u n) = i from hi.2).symm.trans hj.2)
  have hu : E = ⋃ i, B i := by
    ext u
    rw [mem_iUnion]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩
  calc
    _ = ∑ i, ∫ u in B i, f u ∂streamLaw := by
      conv_lhs => rw [hu]
      exact integral_iUnion_fintype hb hd (fun _ => hf.integrableOn)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hfi : EqOn f (fun _ => g (r.after i)) (B i) := by
        intro u hu'
        change f u = g _
        rw [hg u hu'.1,path,he u hu'.1,Node.advance,show r.selector.select (u n) = i from hu'.2]
      rw [setIntegral_congr_fun (hb i) hfi, setIntegral_const, smul_eq_mul,
        show streamLaw.real (B i) = _ from fresh_branch r.selector n E hm i, mul_assoc]

theorem transition (n : ℕ) (f : Node P root n → ℝ) (g : Node P root (n+1) → ℝ)
    (h : ∀ r, ∑ i, r.prob i * g (r.after i) = f r)
    (A : Set Stream) (hA : MeasurableSet[past n] A) :
    (∫ u in A, g (path s (n+1) u) ∂streamLaw) = ∫ u in A, f (path s n u) ∂streamLaw := by
  refine by_state s n (observable_int s _ g) (observable_int s _ f) ?_ A hA
  intro r E hm he
  rw [branch_integral s r E hm he (observable_int s _ g) g (fun _ _ => rfl),h r]
  have heq : EqOn (fun u => f (path s n u)) (fun _ => f r) E :=
    fun u hu => congrArg f (he u hu)
  rw [setIntegral_congr_fun (past_le n _ hm) heq, setIntegral_const,smul_eq_mul]

def test (f : ℝ → ℝ) (n : ℕ) (u : Stream) : ℝ :=
  ∫ x, f x ∂(path s n u).law.μ

theorem test_int (f : ℝ → ℝ) (n : ℕ) : Integrable (test s f n) streamLaw :=
  observable_int s n (fun r => ∫ x, f x ∂r.law.μ)

theorem test_martingale (f : ℝ → ℝ) (hf : Continuous f) {n k : ℕ} (h : n ≤ k)
    (A : Set Stream) (hA : MeasurableSet[past n] A) :
    (∫ u in A, test s f k u ∂streamLaw) = ∫ u in A, test s f n u ∂streamLaw := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine Eq.trans ?_ ih
    exact transition s k (fun r => ∫ x, f x ∂r.law.μ) (fun r => ∫ x, f x ∂r.law.μ)
      (fun r => (r.expected f hf).symm) A (past_mono hk _ hA)

end Anderson.Posterior.Walk
