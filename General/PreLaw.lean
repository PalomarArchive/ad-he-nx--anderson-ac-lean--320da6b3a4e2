module

public import General.BlockReject
public import General.PhysicalMonitor

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Conditional failure at a physical preliminary tile. The same
small-coupling interval works for every volume, eligible score process,
and retained event in the preceding block history. -/
noncomputable section
namespace Anderson.Scheduling
open MeasureTheory Scales Split Set Filter AndersonAC AndersonAC.S45
open AndersonAC.S78 AndersonAC.AgentS45 AndersonAC.Monitor
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} {j : Block d m g} {P : Law}

def PreScore.Admissible (T : PreScore j C) : Prop :=
  ∀ i k, k < (tileOrder j).sites.card → ∀ ω, T.run k ω = true →
    Step C (initial g m) (T.kind i) ((tileOrder j).rem k ω.1) (T.eval i k ω)

theorem PreScore.monitored (T : PreScore j C) (hT : T.Admissible)
    (W : Split P (rarity d)) (hC : 1 ≤ C) (hg : 0 < g) (hs : g ≤ 1) (hn : 1 ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) {A : Set (Sample d m)}
    (hA : MeasurableSet[blocks d m g (number j)] A)
    (hp : 0 < (W.random (ranks capacity) _).real A) :
    W.PhysicalMonitor (ranks capacity) (2*d) C g (startDepth g) m A T.crossing := by
  refine ⟨g^2,T.stopped W hC hg hs hn (by omega) hA hp,Or.inr ⟨by omega,?_⟩,?_⟩
  · simp [Scales.residual]
  · intro i k hk ω hω
    rw [level_start]
    exact hT i k hk ω hω

theorem preliminary_bound (W : Split P (rarity d)) (hd : 1 ≤ d) (hC : 1 ≤ C) :
    ∃ c > 0, ∃ g₀ > 0, ∀ g, 0 < g → g < g₀ →
    ∀ m : ℕ, 4*startDepth g ≤ m →
    ∀ (j : Block d m g) (T : PreScore j C), T.Admissible →
    ∀ A, MeasurableSet[blocks d m g (number j)] A →
    (W.random (ranks capacity) _).real (A ∩ T.rejected) ≤
      (W.random (ranks capacity) _).real A * birthBound c (startDepth g+1) := by
  obtain ⟨Z,hZ,u,hu,H⟩ := W.physical_monitor_cover hC
  obtain ⟨v,hv,G⟩ := Split.raw_cover_bound (2*d) 16 (hC.trans hZ)
  obtain ⟨w,hw,R⟩ := W.ready_small hd
  let a := min (tagExponent d) (eta/4)
  have he := eta_pos
  have ha : 0 < a := lt_min (div_pos (nu_range hd).1 (by norm_num)) (by positivity)
  have ha' : 4*a ≤ eta := by linarith [show a ≤ eta/4 from min_le_right _ _]
  have hc : 0 < a/4 := by positivity
  obtain ⟨n,hn⟩ := eventually_atTop.1 (birthBudget (a := a) hc (by linarith))
  refine ⟨a/4,hc,min (min u v) (min w ((4:ℝ)⁻¹^(n+1))),
    lt_min (lt_min hu hv) (lt_min hw (by positivity)),?_⟩
  intro g hg hg' m hm j T hT A hA
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hg'
  obtain ⟨hgu,hgv⟩ := lt_min_iff.mp h₁
  obtain ⟨hgw,hgn⟩ := lt_min_iff.mp h₂
  have hsmall : g ≤ 1 := hgn.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hdg := depth_growth (n+1) hg hgn.le
  have hmeas : MeasurableSet A := (blocks d m g).le _ _ hA
  apply W.preSlot_bound (ranks capacity) (R g hg hgw) hm (block_nonempty j) hmeas
    (unseen_before j hA) (N := T.crossing) (Set.Subset.refl _)
    (show a ≤ tagExponent d from min_le_left _ _) (hn _ (by omega))
  apply G g hg hgv (startDepth g) m (startDepth g) le_rfl (by omega) (Nat.le_succ _) a ha' P _ W _ (ranks capacity)
    _ A T.crossing hmeas
  intro hp
  exact H g hg hgu (startDepth g) m le_rfl (by omega) _ (ranks capacity) _ A T.crossing _
    hmeas hp (T.monitored hT W hC hg hsmall (by omega) hm hA hp)

end Anderson.Scheduling
