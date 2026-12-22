module

public import General.InverseRows
public import General.PortComparison
public import General.PhysicalShell

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A bound on the physical Green function far from the diagonal
controls the full inverse row sum, uniformly in the initial sweep.
The metric is restricted to the surviving sites at the given prefix. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson AndersonAC AndersonAC.S45 Matrix
open scoped Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {g H C A : ℝ}

theorem restrict_shell {I : Type} [Fintype I] (L : Finset I)
    {dist : I → I → ℝ} (h : ShellBounds d C dist) :
    ShellBounds d C (fun i j : L => dist i.val j.val) := by
  have aux (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∑ i : L, f i.val) ≤ ∑ i, f i := by
    rw [← Finset.sum_subtype L (by intro i; rfl) f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) (fun i _ _ => hf i)
  refine ⟨fun i j => h.nonneg _ _,fun i j => h.symmetric _ _,
    fun i j k => h.triangle _ _ _,fun i => h.self _,?_,?_⟩
  · intro u hu hu' i
    exact (aux (fun j => Real.exp (-u * dist i.val j)) (fun _ => Real.exp_nonneg _)).trans
      (h.count u hu hu' i.val)
  · intro u hu hu' i
    exact (aux (fun j => dist i.val j ^ 2 * Real.exp (-u * dist i.val j))
      (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))).trans (h.second u hu hu' i.val)

def FarEntries (H : ℝ) (T : ∀ a : Block d m g, PreScore a C) (ω : Sample d m)
    (D : Data (Torus d m)) : Prop :=
  ∀ n ≤ visitCount d m g, Prior T ω D n →
    let L := kept (actual T ω) n
    ∀ i j : L, H * power D.t (-2) < S78.physicalDistance d m i.val j.val →
      ‖((D.live L).state D.r).h D.t i j‖ ≤ H / Real.sqrt D.t *
        Real.exp (-D.t * S78.physicalDistance d m i.val j.val / H)

set_option maxHeartbeats 1500000 in
theorem rows_of_far (d : ℕ) (ha : 1 ≤ A) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∃ K > (0:ℝ), ∃ t₀ > 0,
    ∀ {g C : ℝ} {m : ℕ}, 1 ≤ d → 0 < g → g ≤ 1 →
    2 ≤ startDepth g → 4 * startDepth g ≤ m → K ≤ C →
    ∀ (T : ∀ a : Block d m g, PreScore a C) (ω : Sample d m)
      (D : Data (Torus d m)), D.t < t₀ →
    D.Initial A (Data.lattice d m) (Data.coarse d m D.t) →
    FarEntries H T ω D → PrefixRows T ω D := by
  obtain ⟨B,hB,hshell⟩ := physical_shell d
  refine ⟨max B (max A (10*A^3)),hB.trans (le_max_left _ _),?_⟩
  intro H hH
  obtain ⟨hb,hA,hdiag⟩ := (show B ≤ H ∧ A ≤ H ∧ 10*A^3 ≤ H by
    simpa only [max_le_iff] using hH)
  obtain ⟨K,hK,c,_,t,ht,hinv⟩ := AgentS45.Prefix.inverse_row_finite d H (1/2) beta
    (hB.trans hb) (by norm_num) (by norm_num) (by norm_num [beta,S45.delta])
  obtain ⟨u,hu,hbound⟩ := Data.survivor_bounds ha
  obtain ⟨v,hv,hpower⟩ := Data.power_caps
  refine ⟨K,hK,min t (min u v),lt_min ht (lt_min hu hv),?_⟩
  intro g C m hd hg hs hn hm hC T ω D hsmall hinit hfar n hvisit hprior
  rw [lt_min_iff,lt_min_iff] at hsmall
  obtain ⟨ht1,he,_⟩ := hpower D.t D.ht hsmall.2.2
  have hf := logOrder_fresh ω (numerics T ω) (by omega)
  have hc := (prefix_bounds ω (numerics T ω) hd hg hs hn hm n hvisit).1
  have hp := Fintype.card_pos (α := Torus d m)
  have hne := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le hc))
  have hs' := hbound _ D hsmall.2.1 _ _ hinit (actual T ω) n
    (fun l hl => hf l (hl.trans_le hvisit)) hprior hne
  let L := kept (actual T ω) n
  let s := (D.live L).state D.r
  have hk : ‖s.K D.t‖ ≤ 1/2 :=
    hs'.2.1.trans ((add_le_add hinit.contraction he).trans (by norm_num))
  have hpb (i : L) : 1 / H ≤ s.p i ∧ s.p i ≤ H := by
    have hh := hinit.broad i.val
    exact ⟨(one_div_le_one_div_of_le (zero_lt_one.trans_le ha) hA).trans hh.2,
      (Complex.im_le_norm _).trans (hh.1.trans hA)⟩
  have hw : s.F D.t *ᵥ s.p = s.q := by
    funext i
    simpa only [S45.State.F, S45.entryAbsSquare,Matrix.mulVec,dotProduct,mul_comm] using
      AgentS45.ward_diag_row D.t s (D.ward L) i
  have hq (i : L) : |s.q i - s.p i| ≤ H * power D.t beta := by
    have hy := Complex.abs_im_le_norm (s.g i i - s.r i)
    rw [Complex.sub_im] at hy
    exact (hy.trans (hs'.1 i)).trans
      (mul_le_mul_of_nonneg_right hdiag (Real.rpow_nonneg D.ht.le _))
  have hb' := restrict_shell L (hshell H hb m)
  have hr := hinv L D.t s _ D.ht hsmall.1 hb' hk (D.symm L) hpb hw hq (hfar n hvisit hprior)
  have hl : 0 ≤ logFactor D.t := add_nonneg zero_le_one
    (Real.log_nonneg ((one_le_div D.ht).mpr ht1.le))
  exact hr.2.1.trans (mul_le_mul_of_nonneg_right hC hl)

end Anderson.Scheduling
