module

public import General.SweepStep
public import AndersonAC.S45.CumulativeSchurProof

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The retained sites after a list of first-time deletions. A skipped
slot changes nothing. A rejected tile can be represented after rollback
by skips throughout that tile. Every prefix admits the same calculation. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def kept (σ : ℕ → Option ι) : ℕ → Finset ι
  | 0 => Finset.univ
  | j+1 => match σ j with
    | none => kept σ j
    | some i => (kept σ j).erase i

theorem mem_kept (σ : ℕ → Option ι) (i : ι) (n : ℕ) :
    i ∈ kept σ n ↔ ∀ j < n, σ j ≠ some i := by
  induction n with
  | zero => simp [kept]
  | succ n ih =>
    rw [kept,Nat.forall_lt_succ_right,← ih]
    cases he : σ n with
    | none => simp
    | some x => simp [and_comm,ne_comm]

def FreshOrder (σ : ℕ → Option ι) (N : ℕ) : Prop :=
  ∀ j < N, ∀ i, σ j = some i → ∀ k < j, σ k ≠ some i

namespace Data
variable (D : Data ι)

def chain (σ : ℕ → Option ι) (N : ℕ) : S45.Sequence ι where
  length := N
  state := fun j => D.live (kept σ j)
  pivot := σ
  scalar := fun j => match σ j with
    | none => 0
    | some i => D.ξ i

theorem valid_chain {σ : ℕ → Option ι} {N : ℕ} (h : FreshOrder σ N) :
    (D.chain σ N).wellFormed D.t D.r := by
  refine ⟨fun _ _ => D.masked _,?_⟩
  intro k hk
  dsimp only [chain]
  rw [kept]
  cases he : σ k with
  | none => rfl
  | some i =>
    have hi := (mem_kept σ i k).mpr (h k hk i he)
    exact D.step hi

/-- Only the two deterministic pivot inequalities are required in addition
to the physical data. Both current identities concern the same prefix. -/
theorem accumulated {σ : ℕ → Option ι} {N : ℕ} (h : FreshOrder σ N)
    (hpiv : ∀ j < N, ∀ x : (D.live (kept σ j)).live,
      let a := (D.live (kept σ j)).state D.r
      1 - a.K D.t x x ≠ 0 ∧ 0 < a.q x - a.p x * a.F D.t x x) :
    let q := D.chain σ N
    let E := (q.state N).liveᶜ
    let s₀ := (q.state 0).ambient D.r
    pad (q.state N).live (1 - ((q.state N).state D.r).K D.t) =
      pad Eᶜ (schur (1 - s₀.K D.t - q.Jrecord D.t D.r (Finset.range N)) E) ∧
    pad (q.state N).live (((q.state N).state D.r).D D.t) =
      pad Eᶜ (schur (s₀.D D.t + q.Lrecord D.t D.r (Finset.range N)) E) :=
  AgentS45.cumulative_schur_proof (D.chain σ N) D.t D.r D.ht
    (fun i => D.hp.trans_le (D.lower i)) (D.valid_chain h) rfl
    (fun j hj => ⟨D.symm _,D.ward _,hpiv j hj⟩)

end Data
end Anderson.Sweep
