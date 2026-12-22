module

public import General.Provisional
public import General.Homogeneous

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The inverse before a draw uses only the marks actually installed.
Each entry cancels the hidden diagonal at every other site. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45 Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {d m : ℕ} {g H : ℝ} (T : ∀ a : Block d m g, PreScore a H)
variable (j : Block d m g) (E : ℝ) (r : ℂ)

def termValue (k : ℕ) (x : Torus d m) (ω : Sample d m) : ℂ :=
  if ω ∈ used T j k x then ((g * mark x ω : ℝ) : ℂ) + (initial g m : ℂ)*r else 0

def visible (k : ℕ) (ω : Sample d m) : CMat (Torus d m) :=
  homogeneous d m E (initial g m) r + Matrix.diagonal (fun x => termValue T j r k x ω)

def beforeInverse (k : ℕ) (ω : Sample d m) := (visible T j E r k ω)⁻¹

theorem term_known (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g)
    (x : Torus d m) :
    Measurable[atSlot j k] (termValue T j r k x) := by
  have hh := used_known T j hm hk x
  have hu : MeasurableSet (used T j k x) := (atSlot j).le k _ hh
  have hm' : Measurable (termValue T j r k x) := by
    unfold termValue mark
    exact Measurable.ite hu (by fun_prop) measurable_const
  intro B hB
  refine ⟨hm' hB,?_,?_⟩
  · intro n hn u v
    ext ω
    have he := Set.ext_iff.mp (hh.2.1 n hn u v) ω
    rw [mem_preimage] at he
    simp only [mem_preimage,termValue,he]
    rfl
  · intro i z s y hi
    have he := hh.2.2 i z s y hi
    by_cases h : x = location d m i
    · subst x
      have hn : insertStream (location d m i) ((z,0),s) ∉ used T j k (location d m i) := by
        intro hb
        exact hb (unused_live T j hm hk _ i hi)
      simp only [mem_preimage,termValue,he]
      simp only [Equiv.toEmbedding_apply,if_neg hn]
    · simp only [mem_preimage,termValue,he]
      simp only [mark,insertStream,replace,h,if_false,Equiv.toEmbedding_apply]

theorem visible_measurable (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g) :
    Measurable[atSlot j k] (visible T j E r k) := by
  letI : MeasurableSpace (Sample d m) := atSlot j k
  refine Measurable.of_eval_matrix _ fun x y => ?_
  by_cases h : x = y
  · subst y
    simp only [visible,Matrix.add_apply,Matrix.diagonal_apply_eq]
    exact measurable_const.add (term_known T j r hm hk x)
  · simp only [visible,Matrix.add_apply,Matrix.diagonal_apply,if_neg h]
    exact measurable_const

theorem before_measurable (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g) :
    Measurable[atSlot j k] (beforeInverse T j E r k) :=
  Monitor.measurable_matrix_inv.comp (visible_measurable T j E r hm hk)

theorem visible_eq {P : Law} (W : Split P (rarity d))
    (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g)
    (ω : Sample d m) (D : Sweep.Data (Torus d m))
    (hB : D.B = W.physical d m g ω - (E:ℂ) • 1)
    (hv : D.ξ = fun i => g * W.sample (ω.2 i)) (hr : D.r = fun _ => r)
    (ht : D.t = initial g m) :
    visible T j E r k ω = D.full (remaining T j k ω) := by
  rw [visible,← ht,← W.initial_matrix ω D hB hv hr]
  ext x y
  by_cases hxy : x = y
  · subst y
    have hx : ω ∈ used T j k x ↔ x ∉ remaining T j k ω := Iff.rfl
    by_cases h : ω ∈ used T j k x
    · have hnot := hx.mp h
      have htag := used_tagged T j hm hk h
      simp [Data.full,Sweep.matrix,Data.cost,stepValue,termValue,h,hnot,hv,hr,ht,Split.sample,htag,mark]
    · have hy := not_not.mp (mt hx.mpr h)
      simp [Data.full,Sweep.matrix,termValue,h,hy]
  · simp [Data.full,Sweep.matrix,Matrix.diagonal_apply,hxy]

end Anderson.Scheduling
