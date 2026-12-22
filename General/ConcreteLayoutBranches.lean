module

public import General.ConcreteLayoutRounds
public import General.ConcreteLayoutOrdinary

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
For any stage satisfying the incoming bounds, the selected reference is
the diagonal of the positioned endpoint. Thus the same numerical schedule
works for every admissible endpoint without carrying a choice of endpoint
through the probability space.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j : ℕ} {g H C E K cP CP cL CL C₀ : ℝ} {S : Finset (Torus d m)}
variable {U : Anchors d m g} {W : Split P (rarity d)} {A : Finset (Torus d m)}
variable {V : Sample d m → Torus d m → ℝ} {p : Potential (Torus d m)}
variable {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ} {ω : Sample d m}

theorem agrees {t : ℝ} (ht : 0 < t) (hK : 0 < K) (hlo : 1/K ≤ cP)
    (hS : S = p.live) (hV : V ω = p.V)
    (hpos : Positioned p E t s r)
    (hb : InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ s r)
    (A : Finset (Torus d m)) :
    reference S E t K A V ω = (fun x => r x.val) ∧
    denominator S E t K A V ω = SolS78.activeSchur (Potential.grid p.V - (E:ℂ) • 1) S -
      Matrix.diagonal (fun x => (t:ℂ) * r x.val) := by
  have hr : reference S E t K A V ω = (fun x => r x.val) := by
    funext x
    have hc := Recenter.canonical_eq ht hK hlo hpos hb x.val (hS ▸ x.property)
    unfold reference Recenter.canonical
    rw [hV]
    change Recenter.padded E t K S p.V x.val = _
    exact (congrArg (fun L => Recenter.padded E t K L p.V x.val) hS).trans hc
  refine ⟨hr,?_⟩
  rw [denominator,hV,hr]

variable [Nonempty ↥S] {B : StageBoxes d m j g H S}

theorem ordinary_committed {hj : startDepth g ≤ j} {hm : j ≤ m} {hc : 10*H ≤ C}
    {h : (B.ordinaryRound U W C E K A V hj hm hc).Adapted}
    (F : Round.Table h) (ω : Sample d m) (hcons : Round.Consistent F)
    (hK : 0 < K) (hlo : 1/K ≤ cP) (hS : S = p.live) (hV : V ω = p.V)
    (hpos : Positioned p E (level g j m) s r)
    (hb : InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ s r)
    {ξ : Torus d m → ℝ} (hξ : Round.outputs F ω = (fun x => ξ x.val)) :
    B.Committed W (Round.visits F ω)
      (split (Potential.grid (p.advance g j m ξ).V - (E:ℂ) • 1)
        S (fun x => r x.val) ξ (level g j m) (fraction g j m)) C := by
  obtain ⟨hr,hM⟩ := agrees B.positive hK hlo hS hV hpos hb A
  exact Round.committed_ordinary F ω hcons p hS rfl hM hr hξ

theorem final_committed {B : StageBoxes d m m g H S} {hm : startDepth g ≤ m} {hc : 10*H ≤ C}
    {h : (B.finalRound U W C E K A V hm hc).Adapted}
    (F : Round.Table h) (ω : Sample d m) (hcons : Round.Consistent F)
    (hK : 0 < K) (hlo : 1/K ≤ cP) (hS : S = p.live) (hV : V ω = p.V)
    (hpos : Positioned p E (2*height g m) s r)
    (hb : InitialBounds d m (startDepth g) m (factor g) cP CP cL CL C₀ s r)
    (hξ : Round.outputs F ω = (fun x => residualInput W g ω x.val))
    (ht : Potential.Tracks W g ω.2 m p) (hp : p.pending = ∅) :
    B.Committed W (Round.visits F ω)
      (Sweep.residual W g E ω S (fun x => r x.val)) C := by
  have he : 2 * height g m = level g m m := by rw [level,← height_eq hm,two_mul]
  have hpos' : Positioned p E (level g m m) s r := he ▸ hpos
  obtain ⟨hr,hM⟩ := agrees B.positive hK hlo hS hV hpos' hb A
  refine Round.committed_final F ω hcons p hS rfl ?_ hr hξ ht hp
  have hl : (level g m m : ℂ) = 2 * (height g m : ℂ) := by
    rw [← he,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [hl] at hM
  exact hM

theorem committed_transport {L : TileList B.slots} {M : CMat (Torus d m)}
    {t θ : ℝ} {ξ : Torus d m → ℝ}
    (h : B.Committed W L (split M S (fun x => r x.val) ξ t θ) C)
    {S' : Finset (Torus d m)} [Nonempty ↥S'] (he : S = S') :
    ∃ (B' : StageBoxes d m j g H S') (L' : TileList B'.slots),
      B'.Committed W L' (split M S' (fun x => r x.val) ξ t θ) C := by
  subst S'
  exact ⟨B,L,h⟩

end Anderson.Scheduling.Schedule.Replay.StageBoxes
