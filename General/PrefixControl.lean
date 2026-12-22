module

public import General.Pivot
public import General.PhysicalSweep
public import General.TagOrder

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Initial deletion prefix. The physical inputs supply the inverse,
symmetry, and Ward identity. Only quantitative bounds on the retained
state are used to obtain the two Schur identities. -/
noncomputable section
namespace Anderson.Sweep.Data
open Matrix AndersonAC AndersonAC.S45 AndersonAC.S45.Initial
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Data ι)

def Tracked (A : Finset ι) : Prop :=
  let s := (D.live A).state D.r
  IsUnit (1 - s.K D.t) ∧ ∀ i, ‖s.lag D.t i‖ ≤ power D.t beta

def Broad (C : ℝ) : Prop := ∀ i, ‖D.r i‖ ≤ C ∧ 1/C ≤ (D.r i).im

theorem safe {C : ℝ} (ht : D.t < 1) (hb : D.Broad C) {A : Finset ι}
    (h : D.Tracked A) : Safe D.t C ((D.live A).state D.r) :=
  ⟨⟨D.ht,ht⟩,fun i => ⟨(hb i.val).1,(hb i.val).2,(Complex.im_le_norm _).trans (hb i.val).1⟩,
    D.ward A,h.1,h.2⟩

theorem controlled_prefix {C : ℝ} (hC : 1 ≤ C) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (D : Data I),
    D.t < t₀ → D.Broad C →
    ∀ (σ : ℕ → Option I) (N : ℕ), FreshOrder σ N →
    (∀ k < N, D.Tracked (kept σ k)) →
    let q := D.chain σ N
    let E := (q.state N).liveᶜ
    let s₀ := (q.state 0).ambient D.r
    pad (q.state N).live (1 - ((q.state N).state D.r).K D.t) =
      pad Eᶜ (schur (1 - s₀.K D.t - q.Jrecord D.t D.r (Finset.range N)) E) ∧
    pad (q.state N).live (((q.state N).state D.r).D D.t) =
      pad Eᶜ (schur (s₀.D D.t + q.Lrecord D.t D.r (Finset.range N)) E) := by
  obtain ⟨u,hu,hp⟩ := eventually_pivot hC
  refine ⟨min u 1,lt_min hu zero_lt_one,?_⟩
  intro I _ _ D ht hb σ N hf h
  obtain ⟨ht',ht₁⟩ := lt_min_iff.mp ht
  exact D.accumulated hf (fun j hj => hp _ D.ht ht' _ _ (D.safe ht₁ hb (h j hj)))

end Anderson.Sweep.Data
