module

public import General.Observable
public import General.ConcreteLayoutDependence

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Access to a tile's measurements after a job. While the monitor is
running, its proof uses the slot filtration. After commitment, the
level filtration suffices for the rejection decision and all the
values which can affect later tiles.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes.Play
open Scales Split MeasureTheory Function Set OAI.Anderson Seeds AndersonAC

variable {P : Law} {d m j n : ℕ} {g H C : ℝ} {S : Finset (Torus d m)}
variable [Nonempty ↥S] {B : StageBoxes d m j g H S} {i : Fin B.cover.count}
variable {W : Split P (rarity d)} (T : B.Play i W)
variable {A : Set (Sample d m)} {l : ℕ} {R : Torus d m → ℕ → Prop}

/-- What the next tile is allowed to use from this one. -/
structure Recorded (l : ℕ) (R : Torus d m → ℕ → Prop) : Prop where
  done : T.job < l
  coins : T.aux = auxAt T.job _
  matrix : Measurable[info g l R] T.M
  diagonal : Measurable[info g l R] T.r
  stream : ∀ x ∈ T.U.order.sites, T.active x = true →
    ∀ k, R (physicalSite S x) k → Measurable[past k] T.f

variable {T}

theorem Recorded.rank (h : T.Recorded l R) (k : ℕ) :
    Measurable[info g l R] fun ω => ω.1 (T.U.order.index k) :=
  info.read_rank h.done _ k

theorem Recorded.value (h : T.Recorded l R) {x : Numbers S} (hx : x ∈ T.U.order.sites) :
    Measurable[info g l R] (T.U.value T.active T.f T.v x) := by
  unfold Ports.value
  by_cases ha : T.active x = true
  · simp only [ha,ite_true]
    exact info.read_seed _ T.mode.measurable (h.stream x hx ha)
  · simp only [ha,ite_false]
    change Measurable[info g l R] (sign (T.aux x) T.v)
    rw [h.coins]
    exact info.read_sign h.done x.val _

theorem Recorded.test (h : T.Recorded l R) (hp : T.Ready C n) (ha : MeasurableSet[T.history 0] A) :
    MeasurableSet[info g l R] (T.score hp ha).crossing := by
  refine info.determined (T.score hp ha).crossing_known ?_
  intro ω τ he
  exact T.crossing_iff hp ha (he.apply h.matrix) (he.apply h.diagonal)
    (fun k _ => he.apply (h.rank k)) (fun _ hx => he.apply (h.value hx))

theorem Recorded.visit (h : T.Recorded l R) (k : ℕ) :
    @Measurable _ (Numbers S) (info g l R) ⊤ (fun ω => T.U.order.nextSite k ω.1) := by
  intro V hV
  refine info.determined (measurable_fst (T.U.order.next_meas k hV)) ?_
  intro ω τ he
  have hh := T.U.order.next_respects k ω.1 τ.1 (fun a _ => he.apply (h.rank a))
  simp only [mem_preimage,hh]

theorem Recorded.sample (h : T.Recorded l R) {k : ℕ} (hk : k < T.U.order.sites.card) :
    Measurable[info g l R] (T.scalar k) := by
  refine fun V hV => info.determined ((T.history.le _ _ ((T.scalar_known k) hV))) ?_
  intro ω τ he
  have hh := T.U.order.next_respects k ω.1 τ.1 (fun a _ => he.apply (h.rank a))
  have hs : T.scalar k ω = T.scalar k τ := by
    unfold scalar Ports.input
    rw [hh]
    have hm := T.U.order.anti τ.1 (Nat.zero_le k) (T.U.order.mem k hk τ.1)
    exact he.apply (h.value hm)
  simp only [mem_preimage,hs]

end Anderson.Scheduling.Schedule.Replay.StageBoxes.Play
