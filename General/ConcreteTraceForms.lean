module

public import General.ConcreteTraceReserve
public import General.TransferAll
public import AndersonAC.S45.StepLProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The local L-record bound is transported to the original two-port
Dirichlet form. Both sorts of ports at each site share one address. -/
noncomputable section
namespace Anderson.Sweep.SplitSweep
open Matrix AndersonAC AndersonAC.S45
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator

variable {I V : Type} [Fintype I] [DecidableEq I]
variable (D : SplitSweep I) {d N : ℕ} {σ : ℕ → Option I}

def FormBudget (σ : ℕ → Option I) (k : ℕ) :=
  formAbsLe (qform ((D.chain σ k).Lrecord D.t D.ref (Finset.range k)))
    (qform (D.lifted.D D.t)) (power D.t (S45.delta / 10))

theorem unique_site (hf : FreshOrder σ N) (site : I × Bool → V)
    (hinj : Function.Injective fun i => site (i,false))
    (k l : ℕ) (hk : k < N) (hl : l < N) (x y : I × Bool)
    (hx : (D.chain σ N).pivot k = some x) (hy : (D.chain σ N).pivot l = some y)
    (he : site x = site y) : k = l := by
  have aux {i : ℕ} {z : I × Bool} (h : (D.chain σ N).pivot i = some z) :
      z = (z.1,false) := by
    change (σ i).map (fun i => (i,false)) = some z at h
    cases hs : σ i with
    | none => simp [hs] at h
    | some a =>
      rw [hs,Option.map_some,Option.some.injEq] at h
      rw [← h]
  have hxy : x = y := by
    rw [aux hx,aux hy] at he ⊢
    rw [hinj he]
  exact D.unique_pivot hf k l hk hl y (hxy ▸ hx) hy

theorem form_of_tails (d : ℕ) {H c : ℝ} (hH : 1 ≤ H) (hc : 0 < c) :
    ∃ t₀ > 0, ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
      (D : SplitSweep I) {C b : ℝ} {dist : I → I → ℝ}
      (cover : TileCover (P:=I × Bool) (I:=V) d D.t b H (portDist dist)),
    D.Physical C → D.t < t₀ → 0 < b → b ≤ D.t → D.θ ≤ 5/8 → D.Start →
    (∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t) →
    ShellBounds d H (portDist dist) →
    Function.Injective (fun i => cover.site (i,false)) →
    formComparable (qform (D.lifted.D D.t)) (spatialEnergy cover.site b cover.energy) H →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    TraceTails (D.chain σ N) D.t H c D.ref (ports ∅) (portDist dist) →
    FormChecked cover D.ref (ports ∅) (D.chain σ N) → D.FormBudget σ N := by
  obtain ⟨t,ht,htr⟩ := AgentS45.NoReserve.all_transfers d H c hH hc
  refine ⟨t,ht,?_⟩
  intro I V _ _ _ _ D C b dist cover h hs hb hb' hθ h₀ hrow hshell hinj hcomp σ N hf htail hloc
  obtain ⟨blocks,hblk,hsub,htile,hbud⟩ := hloc
  have hfull (x : I × Bool) :
      D.lifted.fourthRow D.t Finset.univ x ≤ 3/4 * rowCap D.t := by
    rw [h.lifted_row]
    exact mul_le_mul (h.share_bounds x.2).2 (hrow x.1)
      (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have hres : ∀ x ∈ ports (∅ : Finset I),
      D.lifted.fourthRow D.t (ports ∅) x ≤ D.θ^2 * rowCap D.t := by
    rintro ⟨i,z⟩ hx
    have hz : z = true := ((mem_ports ∅ _).mp hx).resolve_right (Finset.notMem_empty _)
    subst z
    rw [h.initial_reserves]
    exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
  let q := D.chain σ N
  have hlap := AgentS45.stepLLaplacian_proof _ q D.t D.ref
    (h.valid_chain hf) (fun j _ => h.symm (kept σ j))
  exact (htr _ _ D.t b D.θ _ D.ref (ports ∅) cover q blocks (D.lifted.D D.t)
    h.ht hs hb hb' h.range.1 hθ hshell (h.valid_chain hf) ports_all hblk hsub htile
    (D.unique_site hf cover.site hinj) htail hlap hcomp h₀.zero hfull hres hbud).2.1

theorem form_of_local (d : ℕ) {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ B ≥ (1:ℝ), ∀ H ≥ B, ∃ t₀ > 0,
    ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
      (D : SplitSweep I) {b : ℝ} {dist : I → I → ℝ}
      (cover : TileCover (P:=I × Bool) (I:=V) d D.t b H (portDist dist)),
    D.Physical C → D.t < t₀ → 0 < b → b ≤ D.t → D.θ ≤ 5/8 → D.Start →
    (∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t) →
    (∀ i, |D.ξ i| ≤ R * logFactor D.t ^ 2 * Real.sqrt D.t) →
    ShellBounds d H (portDist dist) → D.Far dist H →
    Function.Injective (fun i => cover.site (i,false)) →
    formComparable (qform (D.lifted.D D.t)) (spatialEnergy cover.site b cover.energy) H →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k ≤ N, FormChecked cover D.ref (ports ∅) (D.chain σ k)) →
    ∀ k ≤ N, D.Budget σ k ∧ D.ReserveBudget σ k (H+1) ∧ D.FormBudget σ k := by
  obtain ⟨B,hB,h⟩ := reserve_of_local d hC hR
  refine ⟨B,hB,?_⟩
  intro H hH
  obtain ⟨c,hc,t,ht,htr⟩ := h H hH
  obtain ⟨u,hu,hform⟩ := form_of_tails d (hB.trans hH) hc
  refine ⟨min t u,lt_min ht hu,?_⟩
  intro I V _ _ _ _ D b dist cover hD hs hb hb' hθ h₀ hr hξ hshell hfar hinj hcomp σ N hf hloc k hk
  obtain ⟨ht',hu'⟩ := lt_min_iff.mp hs
  obtain ⟨hbu,hres,htails⟩ := htr I D dist hD ht' h₀ hr hξ hshell hfar σ N hf
    (fun n hn => (hloc n hn).checked) k hk
  exact ⟨hbu,hres,hform I V D cover hD hu' hb hb' hθ h₀ hr hshell hinj hcomp
    σ k (fun l hl => hf l (hl.trans_le hk)) htails (hloc k hk)⟩

end Anderson.Sweep.SplitSweep
