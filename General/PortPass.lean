module

public import General.FirstExit
public import General.PortTransfer
public import General.Survivors

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! End of the preliminary pass, conditional on its geometric cover
and deterministic spatial estimates. The output concerns the true
state at the end of the accepted deletions, with no reserve. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g H C E : ℝ} {r : ℂ}

def passScores (G : PortCover d m g H C) (E : ℝ) (r : ℂ)
    (hm : startDepth g ≤ m) (hc : 0 ≤ C) :=
  execute (fun j => (G.monitors j).panel) E r hm hc

theorem pass_admissible (G : PortCover d m g H C) (E : ℝ) (r : ℂ)
    (hm : startDepth g ≤ m) (hc : 0 ≤ C) (j : Block d m g) :
    (passScores G E r hm hc j).Admissible := executed_admissible _ _ _ _ _ _

structure Output (A : ℝ) (T : ∀ j : Block d m g, PreScore j C)
    (ω : Sample d m) (D : Data (Torus d m)) : Prop where
  records : Prior T ω D (visitCount d m g)
  active : Fintype.card (Torus d m) ≤ 2 * (firstState T ω).live.card
  deleted : 8 * ((firstState T ω).liveᶜ).card ≤ Fintype.card (Torus d m)
  distance : ∀ x y, (98/100:ℝ) * S78.physicalDistance d m x y - reach d g m ≤
    S78.terminalDistance (S78.nnGraph d m) (firstState T ω).liveᶜ x y
  estimate : D.SurvivorControl A (firstState T ω).live
  state : Prestate D.t (4*A) (pull (firstState T ω).live (Data.lattice d m))
    (pull (firstState T ω).live (Data.coarse d m D.t))
    ((D.live (firstState T ω).live).state D.r)

theorem port_pass {A c : ℝ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hH : 1 ≤ H) (hc : 0 < c) :
    ∃ t₀ > 0, ∀ {g E : ℝ} {m : ℕ} {r : ℂ} (G : PortCover d m g H (4*A))
    (ω : Sample d m) (D : Data (Torus d m)),
    0 < g → g ≤ 1 → 2 ≤ startDepth g → ∀ hm : 4*startDepth g ≤ m,
    let T := passScores G E r (by omega) (by linarith)
    D.t < t₀ → MatchAt T E r ω D →
    D.Initial A (Data.lattice d m) (Data.coarse d m D.t) →
    ShellBounds d H G.dist → G.Comparable D → G.Decay T ω D c →
    Comparison T ω D G.monitors → Output A T ω D := by
  obtain ⟨u,hu,htransfer⟩ := PortCover.transfer_small d hH hc
  obtain ⟨v,hv,hbound⟩ := Data.survivor_bounds hA
  obtain ⟨w,hw,hgood⟩ := all_prefixes hA
  refine ⟨min u (min v w),lt_min hu (lt_min hv hw),?_⟩
  intro g E m r G ω D hg hs hn hm T ht h hinit hshell hcomp hdec hcompare
  simp only [lt_min_iff] at ht
  have hm' : startDepth g ≤ m := by omega
  have hp := hgood hd hg hs hn hm ω D ht.2.2 hinit
  have htr := htransfer G T ω D hg hm' h.scale ht.1 hinit.ready hshell hcomp hdec
  have he (j : Block d m g) : T j = (G.monitors j).panel.score T E r hm' :=
    executes_at (fun a => (G.monitors a).panel) E r hm' (by linarith) j
  have hall := (no_exit hm' h hinit.kernel hp hcompare htr he).1
  obtain ⟨hna,hnd,hdis⟩ := prefix_bounds ω (numerics T ω) hd hg hs hn hm
    (visitCount d m g) le_rfl
  have hf := logOrder_fresh ω (numerics T ω) hm'
  have hne := Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    ((Fintype.card_pos (α := Torus d m)).trans_le hna))
  exact ⟨hall,hna,hnd,hdis,hbound _ D ht.2.1 _ _ hinit _ _ hf hall hne,
    hp (numerics T ω) _ le_rfl hall⟩

end Anderson.Scheduling
