module

public import General.ConstructionRound
public import General.ConcreteTraceLinked
public import General.ConcreteContinuationPrefix

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Running the clearing interval from left to right. At each address
we retain representatives of both the old and current potentials.
They need only agree with the physical potentials on the piece. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set Function AndersonAC.S78 Script
open scoped Classical
set_option maxHeartbeats 1500000

variable {P : Law} {d m j n : ℕ} {g S : ℝ} {W : Split P (rarity d)}
  {T : ∀ i : Block d m g, PreScore i S} {U : Anchors d m g} {X Y : Script d m g}

structure Origin (W : Split P (rarity d)) (T : ∀ i : Block d m g, PreScore i S)
    (U : Anchors d m g) (X : Script d m g) (j : ℕ) {n : ℕ} (p : Piece d m (j+1) n g) where
  old : Sites d m
  marked : Sites d m
  V : Sample d m → Torus d m → ℝ
  known : Measurable[p.space] V
  exactOn : ∀ ω ∈ p.domain, (play W T U X j ω).live = old ∧
    (play W T U X j ω).V = V ω ∧ (interim W T U X j ω).pending = marked

structure Current (W : Split P (rarity d)) (T : ∀ i : Block d m g, PreScore i S)
    (U : Anchors d m g) (X : Script d m g) (j : ℕ) {n : ℕ}
    (L : Pieces d m (j+1) n g) : Prop where
  desc : L.describes (partialState W T U X.J X.R j n)
  past : L.remembers X.J
  source : ∀ k, Nonempty (Origin W T U X j (L.cell k))

theorem Origin.transport {n' : ℕ} {b : Piece d m (j+1) n g} {b' : Piece d m (j+1) n' g}
    (o : Origin W T U X j b) (he : X.Keeps Y n) (hn : laneStart d m (j+1) 1 ≤ n)
    (hsub : b'.domain ⊆ b.domain) (hinc : b.space ≤ b'.space) :
    Nonempty (Origin W T U Y j b') := by
  refine ⟨⟨o.old,o.marked,o.V,o.known.mono hinc le_rfl,?_⟩⟩
  have ha := (lane_succ (d:=d) (m:=m) (j+1)).1.le.trans hn
  have hb := (beforeOrdinary j).trans ((lane_le _ _).trans ha)
  intro ω hω
  rw [he.same_play W T U hb,he.same_interim W T U ha]
  exact o.exactOn ω (hsub hω)

namespace Parameters
variable (p : Parameters W T U)

/-- A local certificate survives every extension past this address. -/
def NextTrial (j : ℕ) (z : Torus d m) : Prop :=
  ∀ (X : Script d m g) (L : Pieces d m (j+1) (atSite (j+1) 1 z) g),
    Current W T U X j L →
    ∃ (Y : Script d m g) (M : Pieces d m (j+1) (atSite (j+1) 1 z + 1) g),
      X.Keeps Y (atSite (j+1) 1 z) ∧ Current W T U Y j M ∧
      ∀ Z, Y.Keeps Z (atSite (j+1) 1 z + 1) →
        p.valid Z (atSite (j+1) 1 z) ∧ Script.Agrees W T U Z p.E p.cP p.C j z

def DoneThrough (X : Script d m g) (j n : ℕ) : Prop :=
  ∃ (Y : Script d m g) (L : Pieces d m (j+1) n g),
    X.Keeps Y (laneStart d m (j+1) 1) ∧ Current W T U Y j L ∧
    ∀ Z, Y.Keeps Z n → ∀ z, atSite (j+1) 1 z < n →
      p.valid Z (atSite (j+1) 1 z) ∧ Script.Agrees W T U Z p.E p.cP p.C j z

variable {p}

theorem DoneThrough.advance {z : Torus d m}
    (h : p.DoneThrough X j (atSite (j+1) 1 z)) (hn : p.NextTrial j z) :
    p.DoneThrough X j (atSite (j+1) 1 z + 1) := by
  obtain ⟨V,L,hv,hl,hprev⟩ := h
  obtain ⟨Y,M,hy,hm,hnew⟩ := hn V L hl
  refine ⟨Y,M,hv.chain hy (lane_bounds _ _ _).1,hm,?_⟩
  intro Z hz x hx
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with he|hlt
  · have he' : ((j+1,(1:Fin 3)),x) = ((j+1,(1:Fin 3)),z) :=
      (decode d m).symm.injective he
    cases (Prod.mk.inj he').2
    exact hnew _ hz
  · exact hprev Z (hy.chain hz (Nat.le_succ _)) x hlt

theorem clear_of_next (p : Parameters W T U) (hcP : 0 < p.cP) (hCP : p.CP ≤ p.C)
    (h : ∀ z, p.NextTrial j z) : p.ClearingStep j := by
  intro hj hjm X L hL hJ ho
  have h₀ : p.DoneThrough X j (laneStart d m (j+1) 1) := by
    refine ⟨X,L,Keeps.refl _ _,⟨?_,hJ,?_⟩,fun _ _ z hz => False.elim
      (not_lt_of_ge (lane_bounds _ _ z).1 hz)⟩
    · intro k ω hω
      rw [partial_first W T U _ _ p.hd p.hg p.hk p.hm hj hjm]
      exact hL _ _ hω
    · intro k
      obtain ⟨V,hV,he⟩ := ho k
      refine ⟨⟨(L.cell k).live,(L.cell k).pending,V,hV,?_⟩⟩
      intro ω hω
      exact ⟨(he ω hω).1,(he ω hω).2,congrArg Potential.pending (hL k ω hω)⟩
  have hRun (n) (ha : laneStart d m (j+1) 1 ≤ n) (hb : n ≤ laneEnd d m (j+1) 1) :
      p.DoneThrough X j n := by
    induction n,ha using Nat.le_induction with
    | base => exact h₀
    | succ n ha ih =>
      have hn := ih (Nat.le_of_succ_le hb)
      let z := (decode d m n).2
      have hz : atSite (j+1) 1 z = n := by
        rw [atSite,← in_lane.mp (And.intro ha hb)]
        exact (decode d m).symm_apply_apply _
      rw [← hz] at hn ⊢
      exact hn.advance (h z)
  obtain ⟨Y,M,hy,hm,hpast⟩ := hRun _ (lane_le _ _) le_rfl
  refine ⟨Y,M,hy,?_,hm.past,?_⟩
  · intro k ω hω
    exact (partial_last W T U _ _ p.hd p.hg p.hk p.hm hj hjm ω).symm.trans (hm.desc k ω hω)
  · intro Z hZ
    have hall (z) := hpast Z hZ z (lane_bounds _ _ z).2
    refine ⟨?_,linked_of_agrees p.hd p.hg (by linarith [p.hs]) p.hk p.hm hj hjm
      hcP p.large hCP p.lower (fun z => (hall z).2)⟩
    intro n ha hb
    let z := (decode d m n).2
    have hz : atSite (j+1) 1 z = n := by
      rw [atSite,← in_lane.mp (And.intro ha hb)]
      exact (decode d m).symm_apply_apply _
    rw [← hz]
    exact (hall z).1

end Parameters
end Anderson.Scheduling.Schedule.Replay
