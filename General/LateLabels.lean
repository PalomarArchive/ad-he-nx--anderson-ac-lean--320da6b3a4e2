module

public import General.MarkTrace
public import General.TrialPlan

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! All birth labels strictly after the midpoint can be tested at once.
Their cardinality is bounded solely in terms of the volume. Earlier
marks are excluded by persistence from the midpoint to the last stage. -/
noncomputable section
namespace Anderson.History
open AndersonAC.S78 Split MeasureTheory

variable {d m n₀ : ℕ} {Ω : Type}

def lateLabels (d m : ℕ) : Finset (BirthLabel (Torus d m)) :=
  (((Finset.range (m+1)).filter (fun j => m/2 < j)) ×ˢ
    (Finset.univ : Finset (BirthType × Torus d m))).image
      (fun z => ⟨z.1,z.2.1,z.2.2⟩)

theorem lateLabels_mem (a : BirthLabel (Torus d m)) :
    a ∈ lateLabels d m ↔ m/2 < a.scale ∧ a.scale ≤ m := by
  constructor
  · intro h
    obtain ⟨⟨j,b⟩,hj,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hh,ht⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hj).1
    exact ⟨ht,Nat.le_of_lt_succ (Finset.mem_range.mp hh)⟩
  · rintro ⟨hj,hm⟩
    exact Finset.mem_image.mpr ⟨(a.scale,a.kind,a.anchor),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm),hj⟩,Finset.mem_univ _⟩,rfl⟩

theorem late_count (slot : BirthLabel (Torus d m) → ℕ) :
    (((lateLabels d m).image slot).card : ℝ) ≤
      2 * ((m:ℝ)+1) * (4:ℝ)^(20*d*m) := by
  have hc : Fintype.card BirthType = 2 := by decide
  have h : ((lateLabels d m).image slot).card ≤
      (m+1)*(2 * (OAI.Anderson.sideLength m)^d) := by
    refine Finset.card_image_le.trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product,Finset.card_univ,Fintype.card_prod,hc,OAI.Anderson.torus_card]
    exact Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) (Finset.card_range _).le)
  have he : OAI.Anderson.sideLength m ^ d = 4 ^ (20*d*m) := by
    rw [OAI.Anderson.sideLength,← pow_mul,show 20*m*d = 20*d*m by ring]
  rw [he] at h
  have hr := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hr
  exact hr.trans_eq (by ring)

variable [MeasurableSpace Ω]

theorem cleared_at_end (H : PendingHistory d m n₀ Ω) (B : BirthProcess Ω)
    (slot : BirthLabel (Torus d m) → ℕ) (hin : ∀ a, H.birth a ⊆ B.event (slot a))
    (hm : n₀ ≤ m/2) {extra : Finset ℕ} {ω : Ω}
    (hs : Survives H B ((lateLabels d m).image slot ∪ extra) ω) :
    ∀ x, ω ∉ H.pending m x := by
  intro x hx
  let a := H.latest m x ω
  have h := H.latestOccurred m x ω hx
  by_cases ha : m/2 < a.scale
  · have hl := (lateLabels_mem a).mpr ⟨ha,h.2.1⟩
    exact hs.2 (slot a) (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem slot hl)))
      (hin a h.2.2)
  · have hw : a.scale ≤ m/2 := le_of_not_gt ha
    by_cases hz : m = 0
    · have hlt : n₀ < a.scale := h.1
      omega
    · exact hs.1 x (H.persistence m (m/2) x ω hm (by omega) hx hw)

end Anderson.History
