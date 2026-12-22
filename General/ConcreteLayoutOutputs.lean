module

public import General.ConcreteLayoutBranches

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Numerical outputs of the two kinds of rounds. Success retains the true
stream reading at every still-physical site. Failed and pending sites
use the recorded values instead, which satisfy the same scalar envelope.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j : ℕ} {g H C E K cP CP cL CL C₀ : ℝ} {S : Finset (Torus d m)}
variable {U : Anchors d m g} {W : Split P (rarity d)} {A : Finset (Torus d m)}
variable {V : Sample d m → Torus d m → ℝ} {p : Potential (Torus d m)}
variable {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}
variable [Nonempty ↥S] {B : StageBoxes d m j g H S}

omit [Nonempty ↥S] in
theorem reveal_iff (A : Finset (Torus d m)) (x : S) :
    reveal S A (Fintype.equivFin ↥S x) = true ↔ x.val ∉ A := by
  have he : physicalSite S (Fintype.equivFin ↥S x) = x.val :=
    congrArg Subtype.val (Equiv.symm_apply_apply _ _)
  rw [reveal,decide_eq_true_eq,he]

section Ordinary
variable {hj : startDepth g ≤ j} {hm : j ≤ m} {hc : 10*H ≤ C}
    {h : (B.ordinaryRound U W C E K A V hj hm hc).Adapted}
    (F : Round.Table h) (ω : Sample d m)

theorem ordinary_envelope (hg : 0 < g) (hs : g ≤ 1/2) (x : S) :
    |Round.outputs F ω x| ≤
      W.inputConstant * logFactor (level g j m) ^ 2 * Real.sqrt (level g j m) := by
  apply Round.output_bound
  · have hl : 1 ≤ logFactor (level g j m) := by
      exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div B.positive).mpr B.unit))
    have h₁ : 1 ≤ W.inputConstant * logFactor (level g j m) ^ 2 :=
      one_le_mul_of_one_le_of_one_le W.inputConstant_ge (one_le_pow₀ hl)
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) h₁
  · intro _
    have hη : 0 ≤ height g m := by unfold height; positivity
    have hle : height g m ≤ Scales.residual g (j-startDepth g) := by
      rw [height_eq (hj.trans hm)]
      exact residual_antitone g (Nat.sub_le_sub_right hm _)
    exact (W.ordinary_envelope hg hs _ hη hle _).trans
      (mul_le_mul_of_nonneg_right W.loss_once (Real.sqrt_nonneg _))

theorem ordinary_outputs (J : Journal d m) (R : Record d m) (hA : A = p.pending)
    (hflag : ∀ i, ω ∈ Round.flag F i → ω ∈ J.event ((j+1,0),B.anchor U i.val))
    (hrep : ∀ x : S, x.val ∈ p.pending ∪ losses U J j ω →
      R.replacement j ω x.val = Round.outputs F ω x) :
    Round.outputs F ω = (fun x => deltaValue W U J R j ω p x.val) := by
  funext x
  unfold deltaValue
  split
  · exact (hrep x (by assumption)).symm
  · rename_i hn
    simp only [Finset.mem_union,not_or] at hn
    have htrue : reveal S A (Fintype.equivFin ↥S x) = true :=
      (reveal_iff A x).mpr (hA.symm ▸ hn.1)
    have hmem : x ∈ B.slots (B.atTile x).val := B.mem_owner x
    have he := (B.address_iff U _ x).mp hmem
    refine Round.flag_real F ω x htrue ?_
    intro hu
    apply hn.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he]; exact hflag _ hu⟩

theorem ordinary_result (hcons : Round.Consistent F) (hg : 0 < g) (hs : g ≤ 1/2)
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
  let _ := inhabited_of_initial hb
  have hE := hS.trans hpos.active.symm
  refine ⟨?_,committed_transport
    (ordinary_committed F ω hcons hK hlo hS hV hpos hb hξ) hE⟩
  intro i
  have hx : i.val ∈ S := hE.symm ▸ i.property
  have hu := ordinary_envelope F ω hg hs ⟨i.val,hx⟩
  rw [hξ] at hu
  exact hu

end Ordinary

section Final
variable {B : StageBoxes d m m g H S} {hm : startDepth g ≤ m} {hc : 10*H ≤ C}
    {h : (B.finalRound U W C E K A V hm hc).Adapted}
    (F : Round.Table h) (ω : Sample d m)

theorem final_outputs (hA : A = ∅) (hpass : ∀ i, ω ∉ Round.flag F i) :
    Round.outputs F ω = (fun x => residualInput W g ω x.val) := by
  funext x
  have htrue : reveal S A (Fintype.equivFin ↥S x) = true :=
    (reveal_iff A x).mpr (by simp [hA])
  exact Round.flag_real F ω x htrue (hpass _)

theorem final_result (hcons : Round.Consistent F)
    (hK : 0 < K) (hlo : 1/K ≤ cP) (hS : S = p.live) (hV : V ω = p.V)
    (hpos : Positioned p E (2*height g m) s r)
    (hb : InitialBounds d m (startDepth g) m (factor g) cP CP cL CL C₀ s r)
    (hξ : Round.outputs F ω = (fun x => residualInput W g ω x.val))
    (ht : Potential.Tracks W g ω.2 m p) (hp : p.pending = ∅) :
    let _ := inhabited_of_initial hb
    ∃ (B : StageBoxes d m m g H s.active) (L : TileList B.slots),
      B.Committed W L (Sweep.residual W g E ω s.active (fun i => r i.val)) C := by
  let _ := inhabited_of_initial hb
  have hc' := final_committed F ω hcons hK hlo hS hV hpos hb hξ ht hp
  unfold Sweep.residual at hc' ⊢
  exact committed_transport hc' (hS.trans hpos.active.symm)

end Final
end Anderson.Scheduling.Schedule.Replay.StageBoxes
