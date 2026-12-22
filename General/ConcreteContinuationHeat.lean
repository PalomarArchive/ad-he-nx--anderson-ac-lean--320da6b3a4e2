module

public import General.ConcreteContinuationColumn
public import General.ConcreteContinuationCoreBound

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A successful physical clearing implies the three assembly estimates
for the actual inverse change between consecutive endpoints. -/
noncomputable section
namespace Anderson.Sweep.HeatChange
open Matrix AndersonAC AndersonAC.S78
open scoped Matrix Classical

theorem of_done {c : ℝ} (hc : 0 < c) :
    ∃ C ≥ (1:ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] {d m : ℕ} {t E : ℝ}
      {U : Finset (Torus d m)} {B : Finset U} {a : Ω → U → ℂ}
      {G : Ω → Matrix U U ℂ} {order : U ≃ Fin (Fintype.card U)}
      {q : S6.StoppedTrial (Ω := Ω) B t a G order} {ω : Ω}
      {p p' : Potential (Torus d m)} {s s' : Endpoint (Torus d m)} {r : Torus d m → ℂ},
      Positioned p E t s r → Positioned p' E t s' r →
      IsUnit (terminalMatrix p E).det → IsUnit (terminalMatrix p' E).det →
      0 < t → t ≤ 1 → 1 ≤ d → (∀ i, c ≤ (r i).im) → Matches q ω p p' s r →
      Bounds C t (survivorDifference s s' t) := by
  have hc' := coreConstant_nonneg hc
  refine ⟨2*(1+coreConstant c),by linarith,?_⟩
  intro Ω _ d m t E U B a G order q ω p p' s s' r hp hp' hu hu' ht ht' hd hr h
  let A := Finset.univ.filter (fun i : U => i.val ∈ p'.live)
  let T := q.state (q.stop ω) ω
  let g' : Matrix U U ℂ := s'.g.submatrix (Subtype.val : U → Torus d m) Subtype.val
  have hA (i : U) : i ∈ A ↔ i ∈ T.active ∧ i ∉ B := by
    simpa [A] using h.survivor i
  have ha (i : U) : c ≤ (a ω i).im := by rw [h.ref]; exact hr _
  have hregular' : Regular A t (a ω) g' := by
    rw [show a ω = (fun i : U => r i.val) from funext h.ref]
    exact (regular_endpoint hp'.damped (fun x => hc.trans_le (hr x))).compress
      (Subtype.val : U → Torus d m) Subtype.val_injective A
      (fun i hi => by rw [hp'.active]; exact (Finset.mem_filter.mp hi).2)
  let Y : Matrix B U ℂ := fun b j => -(deltaAt p p' t r b.val) * (damp p' E t r)⁻¹ b.val j
  have hcol : ∀ j ∈ A, ∀ i ∈ A, g' i j - T.hatG i j = ∑ b : B, T.hatG i b * Y b j :=
    fun j hj i hi => h.final_column hp hp' hu hu' ht hc hr
      j (Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).2
  obtain ⟨_,hbud,hproj⟩ := (q.done_iff ω).mp h.done
  have hcore := core_bounds hc ht ht' hd h.size ha hA (latest q ω _ le_rfl) hregular' hproj Y hcol
  have hadd := (heat_bounds ht hbud A).add hcore ht (by norm_num) hc'
  refine hadd.pad ht (by positivity) (Subtype.val : U → Torus d m) Subtype.val_injective _ ?_ ?_
  · ext i j
    simp only [Matrix.submatrix_apply,survivorDifference,normalizedInverse,hp'.active,
      Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,S6.scaledInverse,cut,A,
      Finset.mem_filter,Finset.mem_univ,true_and,Matrix.sub_apply,h.start,g']
    split_ifs <;> ring
  · intro i j hz
    unfold survivorDifference
    rw [hp'.active]
    exact ite_eq_right (fun h₀ => hz.elim (fun hi => hi ⟨i,h.nested h₀.1⟩ rfl)
      (fun hj => hj ⟨j,h.nested h₀.2⟩ rfl))

end Anderson.Sweep.HeatChange
