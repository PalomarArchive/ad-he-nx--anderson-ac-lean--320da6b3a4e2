module

public import General.ConcreteContinuationPacket
public import General.InstrumentRead
public import General.ConcreteContinuationBootstrap

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A site can feed its ordinary port even when the port index set is
twice as large as the site set. Screening is done before the scalar is
used. At a successful test the measured matrix is exactly the image of
the corresponding physical record, including reserve-only row tests. -/
noncomputable section
namespace AndersonAC.Monitor.Screen
open MeasureTheory S45 Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P I : Type} [Fintype P] [DecidableEq P]
variable [Fintype I] [DecidableEq I]
variable {D : ℕ} {kind : MonitorKind} {L : Finset P}
variable (M : Screen L D kind) (t C : ℝ) (Λ V : Form L)

theorem stepEmb (s : State L) (h : M.test t C Λ V s)
    (e : I ↪ P) (p : I → Prop) (R : Finset I) :
    Step C t kind R (fun i => M.value t s (e i) (p i)) := by
  let S := R.filter (fun i => e i ∈ L ∧ p i)
  have he (i : I) (hi : i ∈ S) : e i ∈ L := (Finset.mem_filter.mp hi).2.1
  by_cases hn : S.Nonempty
  · obtain ⟨i₀,hi₀⟩ := hn
    let _ : Nonempty I := ⟨i₀⟩
    let x₀ : L := ⟨e i₀,he _ hi₀⟩
    let emb : I → L := fun i => if hx : e i ∈ L then ⟨e i,hx⟩ else x₀
    refine Step.ofState P (Fin M.n) S (Finset.filter_subset _ _) L s Λ V M.A M.cols M.B
      emb (fun x => Function.invFun e x.val) M.channel ?_ ?_ ?_ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    · intro i hi hnot z
      by_cases hx : e i ∈ L
      · have hp : ¬p i := fun hh => hnot (Finset.mem_filter.mpr ⟨hi,hx,hh⟩)
        simp [value,hx,hp]
      · simp [value,hx]
    · intro i hi
      simp only [emb,he _ hi,↓reduceDIte]
      exact Function.leftInverse_invFun e.injective i
    · intro i hi z
      simp [emb,value,he _ hi,(Finset.mem_filter.mp hi).2.2]
  · apply Step.off
    intro i hi z
    by_cases hx : e i ∈ L
    · have hp : ¬p i := fun hh => hn ⟨i,Finset.mem_filter.mpr ⟨hi,hx,hh⟩⟩
      simp [value,hx,hp]
    · simp [value,hx]

/-- Failed prestate tests give a zero step, even on paths never used in
the successful sweep. This supplies an everywhere-defined evaluator. -/
theorem screened (s : State L) (e : I ↪ P) (p : I → Prop) (R : Finset I) :
    Step C t kind R (fun i => M.value t s (e i) (M.test t C Λ V s ∧ p i)) := by
  by_cases h : M.test t C Λ V s
  · exact M.stepEmb t C Λ V s h e _ _
  · apply Step.off
    intro i _ z
    by_cases hi : e i ∈ L <;> simp [value,h,hi]

end AndersonAC.Monitor.Screen

namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45 AndersonAC.Monitor
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {I : Type} [Fintype I] [DecidableEq I] {n D : ℕ} {kind : MonitorKind}

namespace Instrument

variable (b : Instrument I n D kind) (B : Matrix I (Fin n) ℝ)

def screenCols (L R : Finset I) (A : Form L) : Screen L D kind :=
  ⟨n,liveCols L R,B.submatrix Subtype.val id,A,b.toChannel L⟩

theorem observe_tagged (L R : Finset I) (t : ℝ) (s : S45.State L) (x : L) (z : ℝ) :
    b.observe B (taggedTicket L R t s x z) =
    (b.toChannel L).read t s (liveCols L R) (B.submatrix Subtype.val id) x z := by
  cases b with
  | kernel S e => exact observe_ticket (.kernel S e) B L t s x z
  | laplace e => exact observe_ticket (.laplace e) B L t s x z
  | lag w e =>
    by_cases hw : w ∈ L <;> simp [observe,taggedTicket,toChannel,hw,Channel.read]
  | row w e =>
    by_cases hw : w ∈ L <;> simp [observe,taggedTicket,toChannel,hw,Channel.read]

theorem observe_step {q : S45.Sequence I} {t : ℝ} {r : I → ℂ}
    (ht : 0 < t) (hw : q.wellFormed t r) (R : Finset I)
    {k : ℕ} (hk : k < q.length) {x : I} (hp : q.pivot k = some x)
    (A : Form (q.state k).live) {p : Prop} (he : p) :
    (b.screenCols B (q.state k).live R A).value t ((q.state k).state r) x p (q.scalar k) =
    b.observe B (readStep q t r R k) := by
  obtain ⟨hx,hh⟩ := readStep_ticket ht hw R hk hp
  rw [hh,b.observe_tagged,Screen.value,dite_eq_left hx,ite_eq_left he]
  rfl

theorem observe_steps {V : Type} (S : Finset V) (q : S45.Sequence I)
    (t : ℝ) (r : I → ℂ) (R : Finset I) (f : V → ℕ) (u : V → CMat (Fin D))
    (h : ∀ k ∈ S, u k = b.observe B (readStep q t r R (f k))) :
    ∑ k ∈ S, u k = b.observe B
      (∑ k ∈ S, q.stepJ t r (f k), ∑ k ∈ S, q.stepL t r (f k),
       ∑ k ∈ S, q.stepLag t r (f k), ∑ k ∈ S, q.stepRow t r R (f k)) := by
  rw [Finset.sum_congr rfl h,← b.observe_sum]
  congr 1
  clear h
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert i S hi ih => simp only [Finset.sum_insert hi,ih]; rfl

end Instrument

namespace SplitSweep

def ordinaryEmb (I : Type) : I ↪ I × Bool :=
  ⟨fun i => (i,false),fun _ _ h => congrArg Prod.fst h⟩

variable (b : Instrument (I × Bool) n D kind) (B : Matrix (I × Bool) (Fin n) ℝ)
variable {U : SplitSweep I} {C : ℝ} {σ : ℕ → Option I} {N : ℕ}

theorem Physical.read (h : U.Physical C) (hf : FreshOrder σ N) (R : Finset (I × Bool))
    {k : ℕ} (hk : k < N) {x : I} (hp : σ k = some x)
    (A : Form (ports (kept σ k))) {p : Prop} (he : p) :
    (b.screenCols B (ports (kept σ k)) R A).value U.t (U.current (kept σ k))
      (ordinaryEmb I x) p (U.ξ x) =
    b.observe B (readStep (U.chain σ N) U.t U.ref R k) := by
  have hp' : (U.chain σ N).pivot k = some (ordinaryEmb I x) := by
    simp [chain,hp]; rfl
  have hs : (U.chain σ N).scalar k = U.ξ x := by simp [chain,hp]
  rw [← hs]
  exact b.observe_step B h.ht (h.valid_chain hf) R hk hp' A he

end SplitSweep
end Anderson.Sweep
