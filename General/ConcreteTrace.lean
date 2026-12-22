module

public import General.ConcreteTraceSequence
public import General.FarRows
public import General.Following

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial trace transfer. A far-entry bound on each admissible prefix
controls the J, L, lag and row increments up to and including the next
step. The constant in the scalar estimate comes from the site support.
All thresholds are independent of the energy, volume and sample. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson AndersonAC AndersonAC.S45 Matrix MeasureTheory
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator Classical

theorem physical_scalars {d m : ℕ} {P : Law} (W : Split P (rarity d))
    {g : ℝ} (hg : 0 < g) :
    ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
      ∀ {A E p : ℝ} {r : ℂ} {D : Data (Torus d m)},
        PhysicalData (g := g) (A := A) W E r p ω D →
        ∀ i, |D.ξ i| ≤ max 1 P.R * Real.sqrt D.t := by
  filter_upwards [W.supported (ranks capacity) (Torus d m)] with ω hw
  intro A E p r D hD i
  have hscale : g ≤ Real.sqrt D.t := by
    rw [hD.2.2.1,initial]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by unfold height; positivity))
  rw [hD.2.2.2.1, abs_mul, abs_of_pos hg, mul_comm]
  exact mul_le_mul ((hw i).trans (le_max_right _ _)) hscale hg.le
    (zero_le_one.trans (le_max_left _ _))

set_option maxHeartbeats 1500000 in
theorem trace_of_far (d : ℕ) {A R : ℝ} (ha : 1 ≤ A) (hr : 1 ≤ R) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∃ c > (0:ℝ), ∃ t₀ > 0,
    ∀ {g C : ℝ} {m : ℕ}, 1 ≤ d → 0 < g → g ≤ 1 →
    2 ≤ startDepth g → 4 * startDepth g ≤ m →
    ∀ (T : ∀ a : Block d m g, PreScore a C) (ω : Sample d m)
      (D : Data (Torus d m)), D.t < t₀ →
    D.Initial A (Data.lattice d m) (Data.coarse d m D.t) →
    (∀ i, |D.ξ i| ≤ R * Real.sqrt D.t) → FarEntries H T ω D →
    ∀ G : PortCover d m g H C, G.dist = S78.physicalDistance d m → G.Decay T ω D c := by
  obtain ⟨B,hB,hshell⟩ := physical_shell d
  refine ⟨max B (max (5 + 6 * (d:ℝ)) (max R (max A (10*A^3)))),
    hB.trans (le_max_left _ _),?_⟩
  intro H hH
  obtain ⟨hb,hdim,hR,hA,hdiag⟩ :=
    (show B ≤ H ∧ 5 + 6 * (d:ℝ) ≤ H ∧ R ≤ H ∧ A ≤ H ∧ 10*A^3 ≤ H by
      simpa only [max_le_iff] using hH)
  have hpos : 1 ≤ H := hr.trans hR
  have hh : 2 ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨c,hc,t,ht,htr⟩ := sequence_tail d H hpos hh hdim
  obtain ⟨u,hu,hbound⟩ := Data.survivor_bounds ha
  obtain ⟨v,hv,hpower⟩ := Data.power_caps
  refine ⟨c,hc,min (min t (1/2)) (min u v),lt_min (lt_min ht (by norm_num)) (lt_min hu hv),?_⟩
  intro g C m hd hg hs hn hm T ω D hsmall hinit hsc hfar G he n hn' hprior
  simp only [lt_min_iff] at hsmall
  obtain ⟨ht1,heps,_⟩ := hpower D.t D.ht hsmall.2.2
  have hf : FreshOrder (actual T ω) (n+1) :=
    fun l hl => logOrder_fresh ω (numerics T ω) (by omega) l (hl.trans_le hn')
  rw [he]
  refine htr _ (D.chain (actual T ω) (n+1)) D.r _ ∅ D.t D.ht
    hsmall.1.1 hsmall.1.2.le (hshell H hb m) (D.valid_chain hf) ?_ ?_ ?_
  · intro i
    have hi := hinit.broad i
    exact ⟨hi.1.trans hA,(one_div_le_one_div_of_le (zero_lt_one.trans_le ha) hA).trans hi.2,
      (Complex.im_le_norm _).trans (hi.1.trans hA)⟩
  · intro k _
    dsimp only [Data.chain]
    cases heq : actual T ω k with
    | none =>
      rw [abs_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.sqrt_nonneg _)
    | some i =>
      exact (hsc i).trans
        (mul_le_mul_of_nonneg_right ((show R ≤ 2*H by linarith).trans
          (le_mul_of_one_le_right (by linarith)
            (one_le_pow₀ (LogLoss.at_small D.ht ht1.le).1))) (Real.sqrt_nonneg _))
  · intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ hk
    have hk' : k ≤ visitCount d m g := hkn.trans hn'.le
    have hfk : FreshOrder (actual T ω) k := fun l hl => hf l (hl.trans hk)
    have hpr : Prior T ω D k := fun l hl => hprior l (hl.trans hkn)
    have hc' := (prefix_bounds ω (numerics T ω) hd hg hs hn hm k hk').1
    have hp := Fintype.card_pos (α := Torus d m)
    have hne := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le hc'))
    have hsurv := hbound _ D hsmall.2.1 _ _ hinit (actual T ω) k hfk hpr hne
    refine ⟨D.symm _,D.ward _,?_,?_,hsurv.2.2.2,?_,hfar k hk' hpr⟩
    · exact hsurv.2.1.trans ((add_le_add hinit.contraction heps).trans (by norm_num))
    · intro i
      have hh' : 10 * A^3 ≤ 2 * (1 + H^2) := by nlinarith
      exact (hsurv.1 i).trans (mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg D.ht.le _))
    · intro i
      have hv' := D.record_valid hfk hinit.ready (hpr k le_rfl)
      exact (hv'.2.2.2 i).trans
        (Real.rpow_le_one D.ht.le ht1.le (by norm_num [beta,S45.delta]))

end Anderson.Scheduling
