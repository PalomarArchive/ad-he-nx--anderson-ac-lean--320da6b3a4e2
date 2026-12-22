module

public import General.ConcreteTraceForms
public import General.ConcreteTracePhysical
public import General.ConcreteContinuationOrdinary

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Sweeping ordinary inputs through the actual potential. The incoming
stage supplies the terminal metric. Local tests give both record budgets
and the change-of-form estimate on every prefix. -/
noncomputable section
namespace Anderson.Sweep
open Scales Scheduling OAI.Anderson AndersonAC AndersonAC.S45
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator

variable {d m j : ℕ} {g E : ℝ}

theorem grid_hopping (V : Torus d m → ℝ) (E : ℝ) :
    ∀ a b, a ≠ b → (Potential.grid V - (E:ℂ) • 1) a b =
      ((CT.hopMatrix d m a b : ℝ) : ℂ) := by
  intro a b hab
  simp only [Potential.grid,CT.hopMatrix, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply_ne hab, ite_eq_right hab]
  push_cast
  rw [smul_zero, add_zero, sub_zero, neg_inj]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem ordinary_hops (s : Potential (Torus d m)) (g E : ℝ) (j : ℕ)
    (r : s.live → ℂ) (ξ : Torus d m → ℝ) : CT.Hops s.live (ordinary s g E j r ξ).S :=
  CT.schur_hops _ (grid_hopping (s.advance g j m ξ).V E) s.live s.liveᶜ
    (fun _ hy => Finset.mem_compl.mpr hy)

open SplitSweep

set_option maxHeartbeats 1100000 in
theorem ordinary_records_of_local (d : ℕ) {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∃ t₀ > 0,
    ∀ {m j : ℕ} {g E : ℝ} (s : Potential (Torus d m))
      (r : s.live → ℂ) (ξ : Torus d m → ℝ),
    0 < m → 0 < g → startDepth g ≤ j → j ≤ m → initial g m ≤ 1 →
    let t := level g j m
    let b := initial g m * t
    let D := ordinary s g E j r ξ
    t < t₀ → EntryWithRows (Potential.grid s.V - (E:ℂ) • 1) s.live r t C →
    (∀ i : s.live, |ξ i| ≤ R * logFactor t^2 * Real.sqrt t) →
    ∀ cover : TileCover (P:=↥s.live × Bool) (I:=Torus d m) d t b H (portDist (onSites s.live)),
    cover.site = (fun x => x.1.val) →
    formComparable (qform (D.lifted.D t)) (spatialEnergy cover.site b cover.energy) H →
    ∀ (σ : ℕ → Option ↥s.live) (N : ℕ), FreshOrder σ N →
    (∀ k ≤ N, FormChecked cover D.ref (ports ∅) (D.chain σ k)) →
    ∀ k ≤ N, D.Budget σ k ∧ D.ReserveBudget σ k (H+1) ∧ D.FormBudget σ k := by
  obtain ⟨B,hB,hpass⟩ := form_of_local d hC hR
  obtain ⟨B₁,_,hshell⟩ := SplitSweep.Physical.port_shell d
  obtain ⟨B₂,_,hfar⟩ := SplitSweep.Physical.port_far_bound d hC
  refine ⟨max B (max B₁ B₂),hB.trans (le_max_left _ _),?_⟩
  intro H hH
  obtain ⟨hb,h₁,h₂⟩ := (show B ≤ H ∧ B₁ ≤ H ∧ B₂ ≤ H by
    simpa only [max_le_iff] using hH)
  obtain ⟨u,hu,hdone⟩ := hpass H hb
  refine ⟨min u 1,lt_min hu zero_lt_one,?_⟩
  intro m j g E s r ξ hm hg hj hj' hinit t b D hs he hξ cover hsite hcomp σ N hf hloc
  obtain ⟨ht',ht1⟩ := lt_min_iff.mp hs
  obtain ⟨h,h₀⟩ := physical_ordinary (ξ := ξ) hg hj hj' hC he.toEntry
  have ht : 0 < t := level_pos hg _ _
  have hb' : 0 < b := mul_pos (by unfold initial height; positivity) ht
  have hbt : b ≤ t := mul_le_of_le_one_left ht.le hinit
  have hinj : Function.Injective (fun i => cover.site (i,false)) := by
    rw [hsite]
    exact Subtype.val_injective
  exact hdone _ _ D (dist := onSites s.live) cover h ht' hb' hbt (fraction_bounds hg hj hj').2
    h₀ (split_rows (advance_before s _ _ _ ξ) he.rows) hξ (hshell H h₁ m s.live)
    (hfar H h₂ h hm ht1.le (ordinary_hops s _ _ _ r ξ) he.metric)
    hinj hcomp σ N hf hloc

end Anderson.Sweep
