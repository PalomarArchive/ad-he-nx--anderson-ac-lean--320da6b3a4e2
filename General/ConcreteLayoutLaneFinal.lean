module

public import General.ConcreteLayoutOutputs
public import General.LaneBuild

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
For the terminal lane every unflagged event is the original successful
trial. Since there are no pending sites, all its slot readings agree
with the residual field. The partition cell determines the physical
entry matrix, even on branches reached after earlier failures.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Lane
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep StageBoxes
open AndersonAC.Monitor MeasureTheory Set Seeds
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

attribute [local instance] Piece.inhabited

variable {P : Law} {d m : ℕ} {g H C E K cP CP cL CL C₀ : ℝ} {S : Finset (Torus d m)}
variable {U : Anchors d m g} {W : Split P (rarity d)} {A : Finset (Torus d m)}
variable {V : Sample d m → Torus d m → ℝ} {p : Potential (Torus d m)}
variable {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}
variable {hm : startDepth g ≤ m} {hc : 10*H ≤ C}

theorem last_round [Nonempty ↥S] {B : StageBoxes d m m g H S}
    {Q : B.Round U W C} {h : Q.Adapted} (F : Round.Table h) (ω : Sample d m)
    (hQ : Q = B.finalRound U W C E K A V hm hc)
    (hcons : Round.Consistent F) (hpass : ∀ i, ω ∉ Round.flag F i)
    (hK : 0 < K) (hlo : 1/K ≤ cP) (hS : S = p.live) (hV : V ω = p.V) (hA : A = p.pending)
    (hpos : Positioned p E (2*height g m) s r)
    (hb : InitialBounds d m (startDepth g) m (factor g) cP CP cL CL C₀ s r)
    (ht : Potential.Tracks W g ω.2 m p) (hp : p.pending = ∅) :
    let _ := inhabited_of_initial hb
    ∃ (B : StageBoxes d m m g H s.active) (L : TileList B.slots),
      B.Committed W L (Sweep.residual W g E ω s.active (fun i => r i.val)) C := by
  subst Q
  exact final_result F ω hcons hK hlo hS hV hpos hb (final_outputs F ω (hA.trans hp) hpass) ht hp

variable {L : Pieces d m m (laneStart d m m 2) g}
variable {D : Lane W U H C m 2 L} {J : Journal d m} {R : Record d m}
variable {C' : ℝ} {T : ∀ b : Block d m g, PreScore b C'}

theorem Last.finalCommit (hd : Last W U E D K hm hc)
    (hL : L.describes (states W T U J R m)) (hw : D.written J)
    (hdim : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g) (hm' : 4*startDepth g ≤ m)
    (hK : 0 < K) (hlo : 1/K ≤ cP) :
    FinalCommit W T U J R E cP CP cL CL C₀ H C := by
  filter_upwards [tracks W T U J R hdim hg hk hm'] with ω htrack
  intro hp hok p s r hpos hb
  obtain ⟨k,hmem⟩ := L.covers ω
  have he : p = (L.cell k).state ω := hL k ω hmem
  have hf (i : (D.boxes k).Used) : ω ∉ Round.flag (D.F k) i :=
    fun hu => hok _ ((hw.flag k i hmem).mpr hu)
  exact last_round (D.F k) ω (hd k) (D.consistent k) hf hK hlo
    (congrArg Potential.live he.symm) (congrArg Potential.V he.symm)
    (congrArg Potential.pending he.symm) hpos hb htrack hp

end Anderson.Scheduling.Schedule.Replay.Lane
