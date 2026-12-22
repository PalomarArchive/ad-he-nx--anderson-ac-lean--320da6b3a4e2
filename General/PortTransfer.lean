module

public import General.PortCover
public import General.PortSymmetry
public import General.TransferAll

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The transfer theorem for actual block addresses. The hypotheses
on the cover, initial energy, and spatial decay never mention global
success, small records or bounds on the observed increments. -/
noncomputable section
namespace Anderson.Scheduling.PortCover
open Split Sweep OAI.Anderson AndersonAC AndersonAC.S45
open scoped Matrix Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g H C c : ℝ} (G : PortCover d m g H C)

def Decay (T : ∀ a : Block d m g, PreScore a C) (ω : Sample d m)
    (D : Data (Torus d m)) (c : ℝ) : Prop :=
  ∀ n < visitCount d m g, Prior T ω D n →
    TraceTails (D.chain (actual T ω) (n+1)) D.t H c D.r ∅ G.dist

def Comparable (D : Data (Torus d m)) :=
  formComparable (qform (D.initialState.D D.t))
    (spatialEnergy G.boxes.site (initial g m ^ 2) G.boxes.energy) H

theorem transfer_small (d : ℕ) (hH : 1 ≤ H) (hc : 0 < c) :
    ∃ t₀ > 0, ∀ {g C : ℝ} {m : ℕ} (G : PortCover d m g H C)
      (T : ∀ a : Block d m g, PreScore a C) (ω : Sample d m) (D : Data (Torus d m)),
    0 < g → startDepth g ≤ m → D.t = initial g m → D.t < t₀ → D.Ready →
    ShellBounds d H G.dist → G.Comparable D → G.Decay T ω D c →
    Transfer T ω D G.monitors := by
  obtain ⟨u,hu,F⟩ := AgentS45.NoReserve.all_transfers d H c hH hc
  refine ⟨min u 1,lt_min hu zero_lt_one,?_⟩
  intro g C m G T ω D hg hm he ht hready hs hcomp hd n hn hprior hchecks
  let q := D.chain (actual T ω) (n+1)
  have hf : FreshOrder (actual T ω) (n+1) :=
    fun l hl => logOrder_fresh ω (numerics T ω) hm l (hl.trans_le hn)
  obtain ⟨ht,ht1⟩ := lt_min_iff.mp ht
  have htpos : 0 < initial g m := he ▸ D.ht
  have hg2 : initial g m ^ 2 ≤ initial g m := by rw [he] at ht1; nlinarith
  have hstep : ∀ k < q.length, (q.stepL D.t D.r k).IsSymm ∧
      q.stepL D.t D.r k *ᵥ (fun _ => 1) = 0 := fun _ hk => D.port_step hf hk
  have hwf := D.valid_chain hf
  have hinit := hready.2
  have hlag := D.starting_lag hready
  have hdec := hd n hn hprior
  have hb := G.local_budgets he hchecks
  unfold Data.Recorded Data.totalJ Data.totalL
  unfold Comparable at hcomp
  rw [he] at hstep hwf hinit hlag hdec hb hcomp ht ⊢
  have hpos : 0 < initial g m := he ▸ D.ht
  refine F _ _ (initial g m) (initial g m ^ 2) (1/4) G.dist D.r ∅ G.boxes q (G.slots (n+1))
    (D.initialState.D (initial g m)) hpos ht (by positivity) hg2 (by norm_num) (by norm_num)
    hs hwf rfl (fun k hk => G.unique_slot hn hk) (fun i => included_subset _ _) ?_ ?_ hdec
    hstep hcomp hlag hinit (by simp) hb
  · intro l _ x hx i hi
    rw [G.tile]
    exact included_site _ _ T hm ω hi hx
  · intro k l hk hl x y hx hy heq
    rw [G.id_site] at heq
    change x = y at heq
    subst y
    exact Data.different_pivots hf hk hl hx hy

end Anderson.Scheduling.PortCover
