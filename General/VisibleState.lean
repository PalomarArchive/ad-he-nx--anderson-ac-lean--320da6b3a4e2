module

public import General.VisibleMatrix
public import General.TagPrestate

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The tentative inverse at a rank is a measurable function of earlier
blocks and the available data of the current block. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45 Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {d m : ℕ} {g H : ℝ} (T : ∀ a : Block d m g, PreScore a H)
variable (j : Block d m g) (E : ℝ) (r : ℂ)

theorem used_respects (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g)
    {ω η : Sample d m} (h : Agrees g (number j+1) ω η) (x : Torus d m) :
    ω ∈ used T j k x ↔ η ∈ used T j k x := by
  rw [used_iff T j hm hk,used_iff T j hm hk]
  by_cases hn : number (home g x) < number j+1
  · have hh := h.2 x hn
    have hu := ((blocks d m g).mono (show number (home g x)+1 ≤ number j+1 from hn) ((T (home g x)).rejected)
      (T (home g x)).rejected_known).2 ω η h
    have ha := (seen_tag j).2 ω η h
    have he := (tileOrder j).respects (x := ω.1) (y := η.1) (k := k)
      (fun a _ => h.1 j (Nat.lt_succ_self _) a)
    simp only [tagged,mem_preimage,hh.1,hu,ha,he]
  · have he : home g x ≠ j := by intro h'; rw [h'] at hn; omega
    simp [he,show ¬number (home g x) < number j by omega]

theorem remaining_respects (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g)
    {ω η : Sample d m} (h : Agrees g (number j+1) ω η) :
    remaining T j k ω = remaining T j k η := by
  ext x
  exact not_iff_not.mp (used_respects T j hm hk h x)

theorem inverse_respects (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g)
    {ω η : Sample d m} (h : Agrees g (number j+1) ω η) :
    beforeInverse T j E r k ω = beforeInverse T j E r k η := by
  have he (x : Torus d m) : termValue T j r k x ω = termValue T j r k x η := by
    have hi := used_respects T j hm hk h x
    by_cases hx : ω ∈ used T j k x
    · have hh := ((used_iff T j hm hk x ω).mp hx).2
      have hn : number (home g x) < number j+1 := by
        rcases hh with hh | hh
        · exact Nat.lt_succ_of_lt hh.1
        · rw [hh.1]; omega
      simp only [termValue,if_pos hx,if_pos (hi.mp hx),mark,(h.2 x hn).2]
    · simp [termValue,hx,mt hi.mpr hx]
  simp only [beforeInverse,visible,he]

def stateAt (k : ℕ) (L : Finset (Torus d m)) (ω : Sample d m) : S45.State L :=
  ⟨S45.restrict (beforeInverse T j E r k ω) L,fun _ => r⟩

theorem state_measurable (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g)
    (L : Finset (Torus d m)) :
    @Monitor.StateMeas (Sample d m) (atSlot j k) L (stateAt T j E r k L) := by
  letI : MeasurableSpace (Sample d m) := atSlot j k
  refine ⟨Measurable.of_eval_matrix _ fun x y => ?_,measurable_const⟩
  exact (before_measurable T j E r hm hk).eval_matrix

theorem state_eq {P : Law} (W : Split P (rarity d))
    (hm : startDepth g ≤ m) {k : ℕ} (hk : k ≤ width d g)
    (ω : Sample d m) (D : Sweep.Data (Torus d m))
    (hB : D.B = W.physical d m g ω - (E:ℂ) • 1)
    (hv : D.ξ = fun i => g * W.sample (ω.2 i)) (hr : D.r = fun _ => r)
    (ht : D.t = initial g m) :
    stateAt T j E r k (remaining T j k ω) ω = (D.live (remaining T j k ω)).state D.r := by
  have he := visible_eq T j E r W hm hk ω D hB hv hr ht
  simp only [stateAt,beforeInverse,he]
  rw [hr]
  exact congrArg (fun A => S45.State.mk A (fun _ => r))
    (current_state D.B D.r D.ξ D.t (remaining T j k ω)).symm

end Anderson.Scheduling
