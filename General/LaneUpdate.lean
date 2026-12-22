module

public import General.ConcreteLayoutOutputs
public import General.LaneBuild
public import General.LaneCells

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Matches between numerical outputs and the replayed ordinary increments.
The retry determines the installed potential only at pending or lost
sites. Every other live site uses exactly its next conditional reveal.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Lane
open Sweep AndersonAC MeasureTheory Scales Split Set Function AndersonAC.S78 StageBoxes AndersonAC.S45
open scoped Classical
attribute [local instance] Piece.inhabited
set_option maxHeartbeats 350000

variable {P : Law} {d m j : ℕ} {g H C E K : ℝ}
variable {W : Split P (rarity d)} {U : Anchors d m g} {J : Journal d m} {R : Record d m}
variable {L : Pieces d m j (laneStart d m (j+1) 0) g} (D : Lane W U H C (j+1) 0 L)

def values (k : L.Key) (ω : Sample d m) (x : Torus d m) : ℝ :=
  if hx : x ∈ (L.cell k).live then Round.outputs (D.F k) ω ⟨x,hx⟩ else 0

def replaceAt (ω : Sample d m) := D.values (L.key ω) ω

variable {D} {hj : startDepth g ≤ j} {hm : j ≤ m} {hc : 10*H ≤ C}

theorem values_eq (k : L.Key) (ω : Sample d m) (x : (L.cell k).live) :
    D.values k ω x = Round.outputs (D.F k) ω x := by
  simp [values,x.property]

theorem Normal.exit (h : Normal W U E D K hj hm hc) (k : L.Key) (l : ℕ) :
    (D.round k).memory l ≤
      info g l (liveAccess g (j+1) (L.cell k).live (L.cell k).pending) := by
  rw [h k]
  exact (D.boxes k).ordinary_exit U W C E K _ _ hj hm hc l

theorem Normal.known (h : Normal W U E D K hj hm hc) (k : L.Key) :
    Measurable[info g (laneEnd d m (j+1) 0) (liveAccess g (j+1) (L.cell k).live (L.cell k).pending)]
      (D.values k) := by
  let : MeasurableSpace (Sample d m) :=
    info g (laneEnd d m (j+1) 0) (liveAccess g (j+1) (L.cell k).live (L.cell k).pending)
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ (L.cell k).live
  · simp only [values,dif_pos hx]
    exact (Round.outputs_known _ _ (D.bounds k _).2).mono (h.exit k _) le_rfl
  · simp only [values,dif_neg hx]
    exact measurable_const


theorem installed {S : Sites d m} [Nonempty ↥S] {B : StageBoxes d m j g H S}
    {Q : B.Round U W C} {h : Q.Adapted} (F : Round.Table h) (ω : Sample d m)
    {A : Sites d m} {V : Sample d m → Torus d m → ℝ}
    (hQ : Q = B.ordinaryRound U W C E K A V hj hm hc)
    {p : Potential (Torus d m)} (hA : A = p.pending)
    (hflag : ∀ i, ω ∈ Round.flag F i → ω ∈ J.event ((j+1,0),B.anchor U i.val))
    (hrep : ∀ x : S, R.replacement j ω x.val = Round.outputs F ω x) :
    Round.outputs F ω = (fun x => deltaValue W U J R j ω p x.val) := by
  subst Q
  exact ordinary_outputs F ω J R hA hflag (fun x _ => hrep x)

theorem Normal.install (h : Normal W U E D K hj hm hc) (hw : D.written J)
    (hr : R.replacement j = D.replaceAt) (k : L.Key) {ω : Sample d m}
    (hk : ω ∈ (L.cell k).domain) {p : Potential (Torus d m)} (hp : p = (L.cell k).state ω) :
    Round.outputs (D.F k) ω =
      fun x => deltaValue W U J R j ω p x.val := by
  refine installed (D.F k) ω (h k) (congrArg Potential.pending hp.symm)
    (fun i => (hw.flag k i hk).mpr) ?_
  intro x
  rw [hr,replaceAt,L.key_eq hk]
  exact values_eq _ _ _

variable {cP CP cL CL C₀ : ℝ} {S : Sites d m} {A : Sites d m}
variable {V : Sample d m → Torus d m → ℝ} {p : Potential (Torus d m)}
variable {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}

theorem normal_round [Nonempty ↥S] {B : StageBoxes d m j g H S}
    {Q : B.Round U W C} {h : Q.Adapted} (F : Round.Table h) (ω : Sample d m)
    (hQ : Q = B.ordinaryRound U W C E K A V hj hm hc)
    (hcons : Round.Consistent F) (hg : 0 < g) (hs : g ≤ 1/2)
    (hK : 0 < K) (hlo : 1/K ≤ cP) (hS : S = p.live) (hV : V ω = p.V)
    (hpos : Positioned p E (level g j m) s r)
    (hb : InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ s r)
    {ξ : Torus d m → ℝ} (hξ : Round.outputs F ω = (fun x => ξ x.val)) :
    let _ := inhabited_of_initial hb
    (∀ i : s.active, |ξ i| ≤ W.inputConstant * logFactor (level g j m)^2 *
      Real.sqrt (level g j m)) ∧
    ∃ (B : StageBoxes d m j g H s.active) (L : TileList B.slots),
      B.Committed W L (split (Potential.grid (p.advance g j m ξ).V - (E:ℂ) • 1)
        s.active (fun i => r i.val) ξ (level g j m) (fraction g j m)) C := by
  subst Q
  exact ordinary_result F ω hcons hg hs hK hlo hS hV hpos hb hξ

def Installed (W : Split P (rarity d)) (U : Anchors d m g) (J : Journal d m)
    (R : Record d m) (ω : Sample d m) (p : Potential (Torus d m)) (j : ℕ)
    (E cP CP cL CL C₀ H C : ℝ) : Prop :=
  let ξ := deltaValue W U J R j ω p
  ∀ (s : S78.Endpoint (Torus d m)) (r : Torus d m → ℂ),
    Positioned p E (level g j m) s r →
    ∀ hb : InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ s r,
    let _ := inhabited_of_initial hb
    (∀ i : s.active, |ξ i| ≤ W.inputConstant * logFactor (level g j m)^2 *
      Real.sqrt (level g j m)) ∧
    ∃ (B : StageBoxes d m j g H s.active) (L : TileList B.slots),
      B.Committed W L (split (Potential.grid (p.advance g j m ξ).V - (E:ℂ) • 1)
        s.active (fun i => r i.val) ξ (level g j m) (fraction g j m)) C

theorem Normal.installed (h : Normal W U E D K hj hm hc) (hw : D.written J)
    (hr : R.replacement j = D.replaceAt) (hg : 0 < g) (hs : g ≤ 1/2)
    (hK : 0 < K) (hlo : 1/K ≤ cP)
    {f : Sample d m → Potential (Torus d m)} (hL : L.describes f) (ω : Sample d m) :
    Installed W U J R ω (f ω) j E cP CP cL CL C₀ H C := by
  intro s r hpos hb
  obtain ⟨k,hmem⟩ := L.covers ω
  have he := hL k ω hmem
  exact normal_round (D.F k) ω (h k) (D.consistent k) hg hs hK hlo
    (congrArg Potential.live he.symm) (congrArg Potential.V he.symm)
    hpos hb (h.install hw hr k hmem he)

end Anderson.Scheduling.Schedule.Replay.Lane
