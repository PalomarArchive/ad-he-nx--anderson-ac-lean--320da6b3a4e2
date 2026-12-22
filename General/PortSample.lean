module

public import General.PortChoose

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The selected value in a finite block, including ordinary reads,
whole-stream clearings, final observations, and auxiliary signs. -/
noncomputable section
namespace Anderson.Scheduling.Ports
open MeasureTheory Scales Split Set Seeds

variable {I ι : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable [Fintype ι] [DecidableEq ι] (U : Ports I ι)
variable (active : I → Bool) (F : Stream → ℝ) (v : ℝ)

def value (i : I) (ω : Trial capacity ι) :=
  if active i then F (seeds (U.site i) ω) else sign (U.aux i) v ω

def input (k : ℕ) (ω : Trial capacity ι) :=
  U.value active F v (U.order.nextSite k ω.1) ω

theorem value_measurable (hF : Measurable F) (i : I) :
    Measurable (U.value active F v i) := by
  unfold value
  split
  · apply hF.comp
    unfold seeds
    fun_prop
  · have hm : Measurable (fun ω : Trial capacity ι => ω.1 (coin (U.aux i))) :=
      (measurable_pi_apply _).comp measurable_fst
    have hh : MeasurableSet (plus (ι := ι) (U.aux i)) := hm (measurableSet_singleton _)
    exact Measurable.ite hh measurable_const measurable_const

theorem input_measurable (hF : Measurable F) (k : ℕ) : Measurable (U.input active F v k) := by
  intro B hB
  have he : U.input active F v k ⁻¹' B =
      ⋃ i : I, {ω : Trial capacity ι | U.order.nextSite k ω.1 = i} ∩
        {ω | U.value active F v i ω ∈ B} := by
    ext ω
    simp [input]
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.inter
    (measurable_fst (U.order.next_meas k (t := {i}) trivial))
    (U.value_measurable active F v hF i hB)

theorem value_only (i : I) {ω η : Trial capacity ι}
    (h : ω.1 (coin (U.aux i)) = η.1 (coin (U.aux i)))
    (hs : seeds (U.site i) ω = seeds (U.site i) η) :
    U.value active F v i ω = U.value active F v i η := by
  simp only [value,hs,sign,plus,mem_setOf_eq,h]

theorem input_adapted (hF : Measurable F) (depth k : ℕ) :
    Measurable[U.history depth (k+1)] (U.input active F v k) := by
  intro B hB
  refine ⟨U.input_measurable active F v hF k hB,?_,?_,?_⟩
  · intro n hn u w
    ext ω
    have hh := U.order.next_respects k (transposeRank (U.order.index n) u w ω.1) ω.1
      (fun l hl => U.order.swap_earlier (hl.trans_le hn) ω.1 u w)
    have he : U.input active F v k (exchange (U.order.index n) u w ω) =
        U.input active F v k ω := by
      unfold input
      change U.value active F v (U.order.nextSite k (transposeRank (U.order.index n) u w ω.1)) _ = _
      rw [hh]
      apply U.value_only
      · simp [exchange,transposeRank,permutations,(U.free n _).symm]
      · rfl
    simp only [mem_preimage,he]
  · intro i z hi _
    rw [U.order.succ] at hi
    have hne := U.site.injective.ne (Finset.mem_erase.mp hi).1.symm
    have hh : Measurable[past depth] (fun s =>
        U.input active F v k (insertStream (U.site i) (z,s))) := by
      letI : MeasurableSpace Stream := past depth
      apply measurable_const'
      intro s r
      refine U.value_only active F v (U.order.nextSite k z.1.1.1) (ω := insertStream (U.site i) (z,s)) (η := insertStream (U.site i) (z,r)) rfl ?_
      simp [seeds,insertStream,replace,hne]
    exact hh hB
  · intro i ω hi
    rw [U.order.succ] at hi
    have hne := coin_injective.ne (U.aux.injective.ne (Finset.mem_erase.mp hi).1.symm)
    have he : U.input active F v k (flip (U.aux i) ω) = U.input active F v k ω := by
      unfold input
      rw [U.next_flip]
      apply U.value_only
      · simp [flip,exchange,transposeRank,permutations,hne]
      · rfl
    simp only [mem_preimage,he]

end Anderson.Scheduling.Ports
