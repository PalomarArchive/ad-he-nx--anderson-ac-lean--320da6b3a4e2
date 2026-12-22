module

public import General.SpatialInputs
public import General.Enlarge
public import General.PortPass

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Local energy data for the preliminary stopping rule follow
uniformly on all prefixes, provided the inverse row sum is controlled.
The budget may be chosen after the Fourier and cover constants. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {g H C A : ℝ}

def PrefixRows (T : ∀ a : Block d m g, PreScore a C) (ω : Sample d m)
    (D : Data (Torus d m)) : Prop :=
  ∀ n ≤ visitCount d m g, Prior T ω D n →
    let s := (D.live (kept (actual T ω) n)).state D.r
    rowNorm (s.P D.t) ≤ C * logFactor D.t

theorem comparison_from_rows (ha : 1 ≤ A) :
    ∃ t₀ > 0, ∀ {d m : ℕ} {g H C : ℝ}, 1 ≤ d → 0 < g → g ≤ 1 →
    2 ≤ startDepth g → 4 * startDepth g ≤ m →
    ∀ (G : PortCover d m g H C) (T : ∀ a : Block d m g, PreScore a C)
    (ω : Sample d m) (D : Data (Torus d m)),
    D.t < t₀ → D.t = initial g m → 0 < H → H^2 * (2*A^2) ≤ C → 2*H ≤ C →
    D.Initial A (Data.lattice d m) (Data.coarse d m D.t) →
    G.usesSpatial → G.Comparable D → PrefixRows T ω D →
    Comparison T ω D G.monitors := by
  obtain ⟨u,hu,hbound⟩ := Data.survivor_bounds ha
  obtain ⟨v,hv,hpower⟩ := Data.power_caps
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro d m g H C hd hg hgs hn hm G T ω D ht he hH hk hC h hu' hc hr j _ k hkw hprior
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp ht
  obtain ⟨hs,heps,_⟩ := hpower D.t D.ht ht2
  have hoff := end_le j k hkw.le
  have hf := logOrder_fresh ω (numerics T ω) (by omega)
  have hc' := (prefix_bounds ω (numerics T ω) hd hg hgs hn hm _ hoff).1
  have hp := Fintype.card_pos (α := Torus d m)
  have hne := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le hc'))
  have hs' := hbound _ D ht1 _ _ h (actual T ω) (offset j k)
    (fun l hl => hf l (hl.trans_le hoff)) hprior hne
  exact G.local_from_row D he hs.le ha hH hk hC h hu' hc j _ hs'
    (heps.trans (by norm_num)) (hr _ hoff hprior)

end Anderson.Scheduling
