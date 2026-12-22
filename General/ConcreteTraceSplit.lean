module

public import General.ConcreteTraceTransfer
public import General.ConcreteTraceSequence
public import General.ConcreteContinuationRows
public import General.ConcreteContinuationExit

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Terminal sweeps with two ports. On a given ordering, local tile tests
are enough to recover the global prefix estimates and the endpoint
budget. The induction obtains tails at the next candidate from preceding
records only, even when the last input carries logarithmic loss. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45 AndersonAC.S45.Initial
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] (D : SplitSweep I)

def portDist (dist : I → I → ℝ) (x y : I × Bool) := dist x.1 y.1

def LocalPass (dist : I → I → ℝ) (H : ℝ) : Prop :=
  ∃ (σ : ℕ → Option I) (N : ℕ),
    FreshOrder σ N ∧ kept σ N = ∅ ∧
    ∀ k ≤ N, Checked D.t H (portDist dist) D.ref (D.chain σ k)

def Far (dist : I → I → ℝ) (H : ℝ) : Prop :=
  ∀ R, ∀ i j : (D.live R).live, H * power D.t (-2) < dist i.val.1 j.val.1 →
    ‖(D.current R).h D.t i j‖ ≤ H / Real.sqrt D.t *
      Real.exp (-D.t * dist i.val.1 j.val.1 / H)

theorem unique_pivot {σ : ℕ → Option I} {N : ℕ} (hf : FreshOrder σ N)
    (k l : ℕ) (hk : k < N) (hl : l < N) (x : I × Bool)
    (ha : (D.chain σ N).pivot k = some x) (hb : (D.chain σ N).pivot l = some x) :
    k = l := by
  have eq {j : ℕ} (hj : (D.chain σ N).pivot j = some x) : σ j = some x.1 := by
    change (σ j).map (fun i => (i,false)) = some x at hj
    cases he : σ j with
    | none => simp [he] at hj
    | some i =>
      rw [he,Option.map_some,Option.some.injEq] at hj
      rw [← hj]
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (hf l hl _ (eq hb) k h (eq ha))
  · exact h
  · exact False.elim (hf k hk _ (eq ha) l h (eq hb))

def FullBudget (σ : ℕ → Option I) (k : ℕ) : Prop :=
  D.Budget σ k ∧ ∀ i, (D.chain σ k).rowRecord D.t D.ref Finset.univ (Finset.range k) i ≤ 1/4

set_option maxHeartbeats 1500000 in
theorem local_to_global (d : ℕ) {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∃ c > (0:ℝ), ∃ t₀ > 0,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (D : SplitSweep I) (dist : I → I → ℝ),
    D.Physical C → D.t < t₀ → D.Start →
    (∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t) →
    (∀ i, |D.ξ i| ≤ R * logFactor D.t ^ 2 * Real.sqrt D.t) →
    ShellBounds d H (portDist dist) → D.Far dist H →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k ≤ N, Checked D.t H (portDist dist) D.ref (D.chain σ k)) →
    ∀ k ≤ N, D.FullBudget σ k ∧
      ∀ res, TraceTails (D.chain σ k) D.t H c D.ref res (portDist dist) := by
  refine ⟨max R (max (5 + 6 * (d:ℝ)) (max (2*C) (10*(2*C)^3))),
    hR.trans (le_max_left _ _),?_⟩
  intro H hH
  obtain ⟨hr,hdim,hc,hdiag⟩ :=
    (show R ≤ H ∧ 5 + 6 * (d:ℝ) ≤ H ∧ 2*C ≤ H ∧ 10*(2*C)^3 ≤ H by
      simpa only [max_le_iff] using hH)
  have hh : 1 ≤ H := hR.trans hr
  have hh' : 2 ≤ H := by linarith
  obtain ⟨c,hc',t,ht,htail⟩ := sequence_tail d H hh hh' hdim
  obtain ⟨u,hu,htransfer⟩ := row_transfer d H c hh hc'
  obtain ⟨v,hv,hstable⟩ := stable_prefix hC
  have hcp : 0 < 2*C := by linarith
  obtain ⟨w,hw,hbeta⟩ := poly_small_power beta ((1/2)/(2*C))
    (by norm_num [beta,S45.delta]) (by positivity)
  refine ⟨c,hc',min (min t u) (min v (min w (1/2))),
    lt_min (lt_min ht hu) (lt_min hv (lt_min hw (by norm_num))),?_⟩
  intro I _ _ D dist h hsmall hstart hrow hξ hshell hfar σ N hf hlocal n
  simp only [lt_min_iff] at hsmall
  have hb : (2*C) * power D.t beta ≤ 1/2 :=
    (le_div_iff₀' hcp).mp (hbeta D.t h.ht hsmall.2.2.1).le
  have hbroad (x : I × Bool) :
      ‖D.ref x‖ ≤ H ∧ 1/H ≤ (D.ref x).im ∧ (D.ref x).im ≤ H := by
    obtain ⟨h₁,h₂⟩ := h.broad_ports x
    exact ⟨h₁.trans hc,(one_div_le_one_div_of_le hcp hc).trans h₂,
      (Complex.im_le_norm _).trans (h₁.trans hc)⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hfn : FreshOrder σ n := fun i hi => hf i (hi.trans_le hn)
    let q := D.chain σ n
    have htails (res) : TraceTails q D.t H c D.ref res (portDist dist) := by
      refine htail _ q D.ref _ res D.t h.ht hsmall.1.1 hsmall.2.2.2.le
        hshell (h.valid_chain hfn) hbroad ?_ ?_
      · intro k _
        dsimp only [q,chain]
        cases heq : σ k with
        | none =>
          rw [abs_zero]
          exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.sqrt_nonneg _)
        | some i =>
          exact (hξ i).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith : R ≤ 2*H) (sq_nonneg _)) (Real.sqrt_nonneg _))
      · intro k hk
        change k < n at hk
        have hfk : FreshOrder σ k := fun l hl => hfn l (hl.trans hk)
        have hbu (l : ℕ) (hl : l ≤ k) : D.FullBudget σ l :=
          (ih l (hl.trans_lt hk) (hl.trans (hk.le.trans hn))).1
        have hst := hstable I D h hsmall.2.1 hstart σ k hfk
          (fun l hl => (hbu l hl).1) k le_rfl
        have hraw := broad_prestate_bounds _ _ _ hst.1 (by linarith) hb
        refine ⟨h.symm _, h.ward _,hst.2.trans (by norm_num),?_,
          h.rows hstart hfk hrow (hbu k le_rfl).2,?_,hfar _⟩
        · intro i
          exact (hraw i).1.trans (mul_le_mul_of_nonneg_right
            (by nlinarith : 10*(2*C)^3 ≤ 2*(1+H^2)) (Real.rpow_nonneg h.ht.le _))
        · intro i
          exact (hst.1.lag_cap i).trans
            (Real.rpow_le_one h.ht.le hst.1.scale.2.le (by norm_num [beta,S45.delta]))
    obtain ⟨hJ,hlag,hrows,_⟩ :=
      htransfer _ D.t _ D.ref q Finset.univ h.ht hsmall.1.2 hshell (h.valid_chain hfn)
        (D.unique_pivot hfn) (htails Finset.univ) (hlocal n hn)
    exact ⟨⟨⟨hJ,fun i _ => hlag i⟩,hrows⟩,htails⟩

theorem success_of_local (d : ℕ) {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∃ t₀ > 0,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (D : SplitSweep I) (dist : I → I → ℝ),
    D.Physical C → D.t < t₀ → D.Start →
    (∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t) →
    (∀ i, |D.ξ i| ≤ R * logFactor D.t ^ 2 * Real.sqrt D.t) →
    ShellBounds d H (portDist dist) → D.Far dist H →
    D.LocalPass dist H → D.Successful := by
  obtain ⟨B,hB,h⟩ := local_to_global d hC hR
  refine ⟨B,hB,?_⟩
  intro H hH
  obtain ⟨_,_,t,ht,htr⟩ := h H hH
  refine ⟨t,ht,?_⟩
  intro I _ _ D dist hD hs h₀ hrow hξ hshell hfar hloc
  obtain ⟨σ,N,hf,hempty,hl⟩ := hloc
  have hb := htr I D dist hD hs h₀ hrow hξ hshell hfar σ N hf hl
  exact ⟨σ,N,hf,hempty,fun k hk => (hb k hk).1.1⟩

end Anderson.Sweep.SplitSweep
