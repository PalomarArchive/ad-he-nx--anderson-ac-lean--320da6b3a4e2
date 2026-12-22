module

public import General.Instrument
public import General.PortPacket

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The dynamic channel on a live set reads the same matrix as the
fixed instrument applied to the newly padded ambient record. -/
noncomputable section
namespace Anderson.Sweep.Instrument
open Matrix AndersonAC AndersonAC.S45 AndersonAC.Monitor
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {I : Type} [Fintype I] [DecidableEq I] {n D : ℕ} {kind : MonitorKind}
variable (b : Instrument I n D kind) (B : Matrix I (Fin n) ℝ)

theorem pullback_pad (L : Finset I) (M : RMat L) :
    pullback B (pad L M) = pullback (B.submatrix (Subtype.val : L → I) id) M := by
  ext i j
  simp only [pullback,Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
  have narrowSum (f : I → ℝ) (g : L → ℝ)
      (hs : ∀ i, i ∉ L → f i = 0) (he : ∀ i : L, f i.val = g i) :
      ∑ i, f i = ∑ i, g i := by
    rw [← Finset.sum_subset (Finset.subset_univ L) (fun u _ hu => hs u hu),
      ← Finset.sum_coe_sort L]
    exact Finset.sum_congr rfl fun u _ => he u
  refine narrowSum _ _ ?_ ?_
  · intro k hk
    have hz (u : I) : pad L M u k = 0 := by
      by_cases hu : u ∈ L <;> simp [pad,hk,hu]
    simp [hz]
  · intro k
    congr 1
    refine narrowSum _ _ ?_ ?_
    · intro u hu
      simp [pad,hu]
    · intro u
      simp [pad,u.property,k.property]

theorem observe_ticket (L : Finset I) (t : ℝ) (s : S45.State L) (x : L) (z : ℝ) :
    b.observe B (ticket L t s x z) =
    (b.toChannel L).read t s Finset.univ (B.submatrix Subtype.val id) x z := by
  cases b with
  | kernel R e =>
    let Z := Jinc t s x z
    change padInto D e (dilation (compressJ R R (compressJ R L Z))) =
      padInto D e (dilation (compressJ R L Z))
    have he : compressJ R R (compressJ R L Z) = compressJ R L Z := by
      ext i j
      simp [compressJ,S45.restrict,pad,i.property,j.property]
    rw [he]
  | laplace e =>
    change ΦL_a2 e (pullback B (pad L (Linc t s x z))) = _
    rw [pullback_pad]
    rfl
  | lag w e =>
    by_cases hw : w ∈ L
    · simp [observe,ticket,toChannel,hw,Channel.read]
    · simp [observe,ticket,toChannel,hw,Channel.read]
  | row w e =>
    by_cases hw : w ∈ L
    · simp [observe,ticket,toChannel,hw,Channel.read]
    · simp [observe,ticket,toChannel,hw,Channel.read]

theorem screen_ticket (L : Finset I) (A : Form L) (t : ℝ) (s : S45.State L)
    (x : I) (hx : x ∈ L) {p : Prop} (hp : p) (z : ℝ) :
    (b.screen B L A).value t s x p z = b.observe B (ticket L t s ⟨x,hx⟩ z) := by
  rw [observe_ticket,Screen.value,dif_pos hx,if_pos hp]
  rfl

end Anderson.Sweep.Instrument
