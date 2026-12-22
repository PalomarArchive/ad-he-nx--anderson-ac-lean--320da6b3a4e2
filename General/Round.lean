module

public import General.TileCommit
public import General.ConcreteLayoutIncoming

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
A fixed live set and a fixed pending set determine the order of the
tiles. The information retained at each address includes earlier
decisions and the next reveal on already processed ordinary sites.
Final sites can use the entire tail when their turn arrives.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open Scales Split MeasureTheory Function Set OAI.Anderson AndersonAC AndersonAC.S45 Seeds
open scoped Classical

variable {P : Law} {d m j : ℕ} {g H C : ℝ} {S : Finset (Torus d m)}
variable [Nonempty ↥S] {B : StageBoxes d m j g H S}
variable {W : Split P (rarity d)} {U : Anchors d m g}

abbrev Used (B : StageBoxes d m j g H S) := {i : Fin B.cover.count // 0 < (B.slots i).card}

def atTile (B : StageBoxes d m j g H S) (x : S) : B.Used :=
  ⟨B.owner x,Finset.card_pos.mpr ⟨x,B.mem_owner x⟩⟩

theorem atTile_eq {x : S} {i : B.Used} (h : x ∈ B.slots i.val) : B.atTile x = i :=
  Subtype.ext (B.owner_eq h)

theorem site_injective : Injective (physicalSite S) := (physicalSite S).injective

theorem numbered_iff (i : Fin B.cover.count) (x : Numbers S) :
    x ∈ B.numbered i ↔ location S x ∈ B.slots i := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
    change Fintype.equivFin ↥S y = x at he
    rw [← he,location,Equiv.symm_apply_apply]
    exact hy
  · intro hx
    exact Finset.mem_map.mpr ⟨location S x,hx,Equiv.apply_symm_apply _ _⟩

structure Round (B : StageBoxes d m j g H S) (U : Anchors d m g) (W : Split P (rarity d))
    (C : ℝ) where
  scale : ℕ
  lane : Fin 3
  start : startDepth g ≤ j
  stop : j ≤ m
  rate : scale ≤ j+1
  room : 10 * H ≤ C
  active : Numbers S → Bool
  more : Bool
  f : Stream → ℝ
  mode : Read W g m j (level g j m) f
  tail : more = true → Measurable[past (j-startDepth g+1)] f
  θ : ℝ
  M₀ : Sample d m → CMat ↥S
  r : Sample d m → ↥S → ℂ

namespace Round

variable (R : B.Round U W C)

def job (i : B.Used) := atSite R.scale R.lane (B.anchor U i.val)

theorem job_inj : Injective R.job := by
  intro i k he
  exact Subtype.ext (B.anchor_inj U (Prod.mk.inj ((decode d m).symm.injective he)).2)

theorem job_lt (i k : B.Used) :
    R.job i < R.job k ↔ B.rank U i.val < B.rank U k.val :=
  (B.rank_atSite U R.scale R.lane _ _).symm

def slot {B : StageBoxes d m j g H S} (x : Numbers S) : B.Used := B.atTile (location S x)

theorem slot_eq (i : B.Used) (x : Numbers S) (hx : x ∈ B.numbered i.val) :
    slot (B := B) x = i := atTile_eq ((numbered_iff _ _).mp hx)

def need (a : ℕ) (x : Torus d m) (n : ℕ) : Prop :=
  ∃ y : Numbers S, physicalSite S y = x ∧ R.active y = true ∧
    ((a ≤ R.job (slot (B := B) y) ∧ n = j-startDepth g) ∨ (R.more = true ∧ n = j-startDepth g+1))

abbrev memory (a : ℕ) := info g a (R.need a)

theorem mono {a b : ℕ} (h : a ≤ b) : R.memory a ≤ R.memory b := by
  refine info.weaken h ?_
  rintro x n ⟨y,he,ha,hh⟩
  exact ⟨n,le_rfl,y,he,ha,hh.imp_left fun v => ⟨h.trans v.1,v.2⟩⟩

theorem entry (i : B.Used) :
    R.memory (R.job i) ≤
      (B.batch i.val (R.job i) (auxAt (R.job i) _) R.active).history (j-startDepth g) 0 :=
  info.entry _ _ _ _ fun x hx h => ⟨x,rfl,h,Or.inl ⟨(slot_eq i x hx).symm ▸ le_rfl,rfl⟩⟩

theorem stream (i : B.Used) {a : ℕ} (ha : R.job i < a) {x : Numbers S}
    (hx : x ∈ B.numbered i.val) :
    ∀ n, R.need a (physicalSite S x) n → Measurable[past n] R.f := by
  rintro n ⟨y,hy,_,h⟩
  obtain rfl := (physicalSite S).injective hy
  rcases h with ⟨hl,_⟩|⟨he,rfl⟩
  · rw [slot_eq i y hx] at hl
    exact (ha.not_ge hl).elim
  · exact R.tail he

structure Adapted : Prop where
  matrix : ∀ i : B.Used, Measurable[R.memory (R.job i)] R.M₀
  diagonal : ∀ i : B.Used, Measurable[R.memory (R.job i)] R.r

variable {R} (ha : R.Adapted)

structure Input (R : B.Round U W C) (i : B.Used) where
  M : Sample d m → CMat ↥S
  known : Measurable[R.memory (R.job i)] M

variable {i : B.Used} (D : R.Input i)

def Input.trial (ha : R.Adapted) (D : R.Input i) : B.Play i.val W where
  job := R.job i
  aux := auxAt (R.job i) _
  active := R.active
  v := level g j m
  f := R.f
  mode := R.mode
  variance := fun _ _ => rfl
  θ := R.θ
  initialLive := B.onEntry U i.val
  M := D.M
  r := R.r
  matrix_known := D.known.mono (R.entry i) le_rfl
  reference_known := (ha.diagonal i).mono (R.entry i) le_rfl

theorem Input.ready (ha : R.Adapted) (D : R.Input i) : (D.trial ha).Ready C R.scale :=
  ⟨R.start,R.stop,R.rate,R.room,by rw [Play.size]; exact i.property⟩

theorem Input.recorded {a : ℕ} (ha : R.Adapted) (D : R.Input i) (hl : R.job i < a) :
    (D.trial ha).Recorded a (R.need a) :=
  ⟨hl,rfl,D.known.mono (R.mono hl.le) le_rfl,
    (ha.diagonal i).mono (R.mono hl.le) le_rfl,fun _ hx _ => R.stream i hl hx⟩

end Round
end Anderson.Scheduling.Schedule.Replay.StageBoxes
