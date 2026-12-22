module

public import General.ConcreteLayoutPass
public import General.ConcreteContinuationEntry

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Entering a tile uses all the diagonal increments from earlier tiles
and none from later tiles. This description is independent of every
permutation, including ranks chosen by a retry.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {d m j : ℕ} {g H : ℝ} {S : Finset (Torus d m)}
variable (B : StageBoxes d m j g H S) (U : Anchors d m g)

def owner (x : S) := (B.unique_slot x).choose

theorem mem_owner (x : S) : x ∈ B.slots (B.owner x) :=
  (B.unique_slot x).choose_spec.1

theorem owner_eq {x : S} {i : Fin B.cover.count} (h : x ∈ B.slots i) : B.owner x = i :=
  (B.unique_slot x).unique (B.mem_owner x) h

def onEntry (i : Fin B.cover.count) :=
  Finset.univ.filter fun x : S => B.rank U i ≤ B.rank U (B.owner x)

theorem mem_onEntry (i : Fin B.cover.count) (x : S) :
    x ∈ B.onEntry U i ↔ B.rank U i ≤ B.rank U (B.owner x) := by
  simp [onEntry]

def incoming (i : Fin B.cover.count) (θ : ℝ) (M0 : CMat ↥S)
    (r : ↥S → ℂ) (ξ : ↥S → ℝ) : CMat ↥S :=
  M0 + Matrix.diagonal fun x =>
    if B.rank U (B.owner x) < B.rank U i then
      (Real.sqrt (1-θ) : ℂ) * ξ x + (level g j m : ℂ) * (1-(θ:ℂ)) * r x
    else 0

theorem rank_atSite (s : ℕ) (k : Fin 3) (i l : Fin B.cover.count) :
    B.rank U i < B.rank U l ↔ atSite s k (B.anchor U i) < atSite s k (B.anchor U l) := by
  rw [B.rank_iff]
  simp only [address,atSite_eq,Nat.add_lt_add_iff_left]

theorem onEntry_eq (i : Fin B.cover.count) (L : TileList B.slots) (hL : L.rank = B.rank U) :
    B.onEntry U i = kept L.sequence (L.time i 0) := by
  ext x
  rw [B.mem_onEntry,mem_kept,← hL]
  constructor
  · intro h l hl he
    have hu : L.time i 0 < L.length := L.time_lt i (TileList.span_pos _)
    obtain ⟨k,_,hx⟩ := L.active l (hl.trans hu) x he
    have hy : x ∈ B.slots (L.tile l (hl.trans hu)) := hx ▸ L.mem _ k
    have h₁ := Fin.le_def.mp h
    rw [B.owner_eq hy,L.rank_tile] at h₁
    have h₂ : l / TileList.span ↥S < (L.rank i).val := by
      rw [Nat.div_lt_iff_lt_mul (TileList.span_pos _),Nat.mul_comm]
      simpa only [TileList.time,zero_add] using hl
    exact h₂.not_ge h₁
  · intro h
    by_contra! hlt
    obtain ⟨k,hk⟩ := L.onto _ x (B.mem_owner x)
    have hs : k.val < TileList.span ↥S :=
      k.isLt.trans_le ((Finset.card_le_univ _).trans (Nat.le_succ _))
    exact h _ (L.time_earlier hlt hs 0) ((L.time_sequence _ _).trans (congrArg some hk))

theorem incoming_eq (i : Fin B.cover.count) (D : SplitSweep ↥S) (ht : D.t = level g j m) :
    B.incoming U i D.θ (D.full Finset.univ) D.r D.ξ = D.full (B.onEntry U i) := by
  ext x y
  by_cases h : x = y
  · subst y
    by_cases hx : B.rank U (B.owner x) < B.rank U i
    · simp [incoming,SplitSweep.full,SplitSweep.cost,stepValue,SplitSweep.scale,SplitSweep.mass,
        SplitSweep.offset,B.mem_onEntry,hx,hx.not_ge,ht]
      ring
    · simp [incoming,SplitSweep.full,SplitSweep.cost,stepValue,SplitSweep.scale,SplitSweep.mass,
        SplitSweep.offset,B.mem_onEntry,hx,not_lt.mp hx]
  · simp [incoming,SplitSweep.full,h]

theorem start_matrix (V V₀ : CMat (Torus d m)) (r : ↥S → ℂ) (ξ : Torus d m → ℝ) (θ : ℝ)
    (h : V₀ = before V S ξ θ) :
    (split V S r ξ (level g j m) θ).full Finset.univ =
    SolS78.activeSchur V₀ S - Matrix.diagonal (fun x => (level g j m : ℂ) * r x) := by
  rw [h,before,(active_damping V _ S).2,SplitSweep.full_univ]
  rfl

theorem incoming_split (i : Fin B.cover.count) (V V₀ : CMat (Torus d m))
    (r : ↥S → ℂ) (ξ : Torus d m → ℝ) (θ : ℝ) (h : V₀ = before V S ξ θ) :
    B.incoming U i θ
      (SolS78.activeSchur V₀ S - Matrix.diagonal (fun x => (level g j m : ℂ) * r x))
      r (fun x => ξ x.val) =
      (split V S r ξ (level g j m) θ).full (B.onEntry U i) := by
  rw [← start_matrix V V₀ r ξ θ h]
  exact B.incoming_eq U i _ rfl

end Anderson.Scheduling.Schedule.Replay.StageBoxes
