module

public import General.PhysicalRead

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! First exit for the committed preliminary sweep. No global
probability hypothesis enters. Only the local deterministic comparison
and transfer of the four observed records are needed. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45 AndersonAC.Monitor
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g A : ℝ} {T : ∀ j : Block d m g, PreScore j (4*A)}
variable {M : ∀ j : Block d m g, Design j (4*A)}
variable {E : ℝ} {r : ℂ} {ω : Sample d m} {D : Data (Torus d m)}

theorem before_exit (h : MatchAt T E r ω D) (hp : GoodPrefixes ω g A D)
    (hc : Comparison T ω D M) {j : Block d m g} (ha : ω ∉ (T j).rejected)
    {k : ℕ} (hk : k < width d g) (hh : Prior T ω D (offset j k)) :
    (M j).panel.safeAt T E r k ω := by
  refine ⟨⟨hk,((accepts T ω j).mpr ha).2⟩,?_⟩
  have he : remaining T j k ω = kept (actual T ω) (offset j k) := by
    rw [remaining,committed_order T j ω ha]
  rw [he,h.state j ha k hk]
  apply (M j).tests_of_data
  · have hs := hp (numerics T ω) _ (end_le j _ hk.le) hh
    dsimp only at hs
    rw [h.scale] at hs
    exact hs
  · exact hc j ha k hk hh

theorem checked_through (hm : startDepth g ≤ m) (h : MatchAt T E r ω D)
    (hp : GoodPrefixes ω g A D) (hc : Comparison T ω D M)
    (hT : ∀ j, T j = (M j).panel.score T E r hm)
    {n : ℕ} (hn : Prior T ω D n) : Checks T ω D M (n+1) := by
  intro j k hk hl
  by_cases ha : ω ∈ (T j).rejected
  · rw [failed_zero T ω D hm j ha hk]
    exact (M j).bounds_zero (h.scale ▸ D.ht.le)
  intro i
  have hs : partialSum (((M j).panel.score T E r hm).sample i) k ω =
      ((M j).instrument i).observe (M j).B (Deltas T ω D j k) := by
    rw [partialSum,Deltas,Instrument.observe_sum]
    refine Finset.sum_congr rfl fun l hmem => ?_
    have hlt := Finset.mem_range.mp hmem
    have hl' : l < width d g := hlt.trans_le hk
    refine sample_entry _ hm h ha i hl' (before_exit h hp hc ha hl' ?_)
    intro p hle
    exact hn p (by unfold offset at *; omega)
  rw [← hs]
  apply le_of_not_gt
  intro hgt
  have hb : ω ∈ ((M j).panel.score T E r hm).crossing := ⟨i,k,hgt⟩
  rw [← hT j] at hb
  exact ha (Or.inr hb)

theorem no_exit (hm : startDepth g ≤ m) (h : MatchAt T E r ω D)
    (hinit : constantKernel (D.initialState.D D.t)) (hp : GoodPrefixes ω g A D)
    (hc : Comparison T ω D M) (ht : Transfer T ω D M)
    (hT : ∀ j, T j = (M j).panel.score T E r hm) :
    Prior T ω D (visitCount d m g) ∧ Checks T ω D M (visitCount d m g) := by
  have H (n : ℕ) (hn : n ≤ visitCount d m g) : Prior T ω D n := by
    induction n with
    | zero =>
      intro l hl
      rw [Nat.eq_zero_of_le_zero hl]
      exact D.zero_record _ hinit
    | succ n ih =>
      have hh := ih (by omega)
      intro l hl
      rcases Nat.eq_or_lt_of_le hl with hq | hq
      · rw [hq]
        exact ht n hn hh (checked_through hm h hp hc hT hh)
      · exact hh l (by omega)
  have he := H _ le_rfl
  exact ⟨he,fun j k hk hl => checked_through hm h hp hc hT he j k hk (by omega)⟩

end Anderson.Scheduling
