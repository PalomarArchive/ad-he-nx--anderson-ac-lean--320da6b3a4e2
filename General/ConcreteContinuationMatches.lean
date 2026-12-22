module

public import General.ConcreteDecayOutcome
public import General.ConcreteTracePosition

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The data linking a successful heating trial to a physical clearing.
A core site may receive any real value. Only pivots outside the core
must agree with the successive trial increments. -/
noncomputable section
namespace Anderson.Sweep.HeatChange
open AndersonAC AndersonAC.S78 Scheduling.Schedule.Replay
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {d m : ℕ} {t : ℝ} {U : Finset (Torus d m)}
  {B : Finset U} {a : Ω → U → ℂ} {G : Ω → Matrix U U ℂ}
  {order : U ≃ Fin (Fintype.card U)}

structure Matches (q : S6.StoppedTrial (Ω := Ω) B t a G order) (ω : Ω)
    (p p' : Potential (Torus d m)) (s : Endpoint (Torus d m)) (r : Torus d m → ℂ) : Prop where
  active : U = p.live
  survivors : p'.live = U \ Metric.trialGroup q ω
  unchanged : ∀ i, i ∉ (p.live \ p'.live) → p.V i = p'.V i
  start : ∀ i k : U, G ω i k = s.g i k
  ref : ∀ i : U, a ω i = r i
  edit : ∀ k < q.stop ω, p'.V (q.pivot k ω) = p.V (q.pivot k ω) + q.residual k ω
  done : q.outcome ω = .done
  size : (B.card:ℝ) ≤ S6.coreCap d t

variable {q : S6.StoppedTrial (Ω := Ω) B t a G order} {ω : Ω}
  {p p' : Potential (Torus d m)} {s : Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem active_iff (q : S6.StoppedTrial (Ω := Ω) B t a G order) (ω : Ω)
    (k : ℕ) (hk : k ≤ q.stop ω) (x : U) :
    x ∈ (q.state k ω).active ↔ ∀ l < k, q.pivot l ω ≠ x := by
  induction k with
  | zero => simp [q.initial_active]
  | succ k ih =>
    obtain ⟨_,_,he,_⟩ := q.heat k ω hk
    rw [he,Finset.mem_erase,ih (Nat.le_of_succ_le hk)]
    constructor
    · rintro ⟨hne,h⟩ l hl
      rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl)) with hlt | rfl
      · exact h l hlt
      · exact Ne.symm hne
    · intro h
      exact ⟨Ne.symm (h _ (Nat.lt_succ_self _)),fun l hl => h _ (Nat.lt_succ_of_lt hl)⟩

namespace Matches
variable (h : Matches q ω p p' s r)
include h

theorem nested : p'.live ⊆ U := h.survivors ▸ Finset.sdiff_subset

theorem survivor (x : U) : x.val ∈ p'.live ↔
    x ∈ (q.state (q.stop ω) ω).active ∧ x ∉ B := by
  rw [h.survivors,Metric.trialGroup,Metric.edits,active_iff q ω _ le_rfl]
  have hm : x.val ∈ B.map (Function.Embedding.subtype _) ↔ x ∈ B := by
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
      exact Subtype.ext (show y.val = x.val from he) ▸ hy
    · exact fun hx => Finset.mem_map.mpr ⟨x,hx,rfl⟩
  rw [Finset.mem_sdiff,Finset.mem_union,hm]
  simp [not_or,and_comm]

theorem removed (k : ℕ) (hk : k < q.stop ω) : (q.pivot k ω).val ∉ p'.live := by
  intro hi
  exact ((active_iff _ _ _ le_rfl _).mp ((h.survivor _).mp hi).1) k hk rfl

theorem survivor_at (k : ℕ) (hk : k ≤ q.stop ω) (x : U) (hx : x.val ∈ p'.live) :
    x ∈ (q.state k ω).active :=
  (active_iff _ _ _ hk _).mpr (fun l hl =>
    (active_iff _ _ _ le_rfl _).mp ((h.survivor _).mp hx).1 l (hl.trans_le hk))

end Matches
end Anderson.Sweep.HeatChange
