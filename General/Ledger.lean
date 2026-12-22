module

public import General.PreInputs

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! An ambient ledger for the four records. Its entries are immutable
after each pivot and an entire skipped block adds zero, including on
sites which may be deleted later. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

abbrev Packet (I : Type) := CMat I × RMat I × (I → ℂ) × (I → ℝ)

namespace Data
variable {I : Type} [Fintype I] [DecidableEq I] (D : Data I) (σ : ℕ → Option I)

def entry (k : ℕ) : Packet I :=
  let q := D.chain σ 0
  (q.stepJ D.t D.r k, q.stepL D.t D.r k, q.stepLag D.t D.r k,
   q.stepRow D.t D.r Finset.univ k)

def ledger (n : ℕ) : Packet I := ∑ k ∈ Finset.range n, D.entry σ k

def within (u : Packet I) : Prop :=
  ‖u.1‖ ≤ power D.t (S45.delta / 10) ∧
  formAbsLe (qform u.2.1) (qform (D.initialState.D D.t)) (power D.t (S45.delta / 10)) ∧
  (∀ i, ‖u.2.2.1 i‖ ≤ power D.t beta) ∧
  ∀ i, u.2.2.2 i ≤ 1 / 4

theorem ledger_eq (n : ℕ) :
    D.ledger σ n =
    (D.totalJ σ n, D.totalL σ n, (D.chain σ n).lagRecord D.t D.r (Finset.range n),
      (D.chain σ n).rowRecord D.t D.r Finset.univ (Finset.range n)) := by
  induction n with
  | zero =>
    simp [ledger,totalJ,totalL,S45.Sequence.Jrecord,S45.Sequence.Lrecord,
      S45.Sequence.lagRecord,S45.Sequence.rowRecord]
    rfl
  | succ n ih =>
    rw [ledger,Finset.sum_range_succ,← ledger,ih]
    simp only [totalJ,totalL,S45.Sequence.Jrecord,S45.Sequence.Lrecord,
      S45.Sequence.lagRecord,S45.Sequence.rowRecord,Finset.sum_range_succ]
    rfl

theorem recorded_iff (n : ℕ) : D.Recorded σ n ↔ D.within (D.ledger σ n) := by
  rw [ledger_eq]
  rfl

theorem entry_none {k : ℕ} (h : σ k = none) : D.entry σ k = 0 := by
  have he : kept σ (k+1) = kept σ k := by rw [kept,h]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [entry,S45.Sequence.stepJ,chain,h]
  · simp [entry,S45.Sequence.stepL,chain,h]
  · funext i
    simp [entry,S45.Sequence.stepLag,chain,he]
  · funext i
    simp [entry,S45.Sequence.stepRow,chain,he]

theorem same_ledger {k : ℕ} (h : σ k = none) : D.ledger σ (k+1) = D.ledger σ k := by
  rw [ledger,Finset.sum_range_succ,D.entry_none σ h,add_zero,ledger]

theorem same_record {k : ℕ} (h : σ k = none) : D.Recorded σ (k+1) ↔ D.Recorded σ k := by
  rw [recorded_iff,D.same_ledger σ h,← recorded_iff]

theorem zero_record (h : constantKernel (D.initialState.D D.t)) : D.Recorded σ 0 := by
  have h1 : 0 ≤ power D.t (S45.delta / 10) := Real.rpow_nonneg D.ht.le _
  have h2 : 0 ≤ power D.t beta := Real.rpow_nonneg D.ht.le _
  rw [recorded_iff,ledger,Finset.range_zero,Finset.sum_empty]
  change ‖(0 : CMat I)‖ ≤ _ ∧ formAbsLe (qform (0 : RMat I)) _ _ ∧
    (∀ i : I, ‖(0 : ℂ)‖ ≤ _) ∧ ∀ i : I, (0 : ℝ) ≤ 1 / 4
  refine ⟨by simpa using h1,fun f => ?_,fun _ => by simpa using h2,fun _ => by norm_num⟩
  have hz : qform (0 : RMat I) f = 0 := by simp [qform]
  rw [hz,abs_zero]
  exact mul_nonneg h1 (h.2.1 f)

end Data
end Anderson.Sweep
