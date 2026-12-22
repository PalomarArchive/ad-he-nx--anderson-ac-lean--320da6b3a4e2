module

public import General.PortRow
public import General.PortLaplacian

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! All four components of a ledger entry are the padded one-step
increments evaluated on the current live inverse. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {L : Finset I} {x : I}

def ticket (L : Finset I) (t : ℝ) (s : S45.State L) (x : L) (z : ℝ) : Packet I :=
  (pad L (Jinc t s x z),pad L (Linc t s x z),
    (fun u => if h : u ∈ L then lagInc t s x z ⟨u,h⟩ else 0),
    (fun u => if h : u ∈ L then fourthProxy t s Finset.univ ⟨u,h⟩ x z / rowCap t else 0))

namespace Data
variable (D : Data I) (σ : ℕ → Option I)

theorem entry_ticket {k : ℕ} (h : σ k = some x) (hx : x ∈ kept σ k) :
    D.entry σ k =
    ticket (kept σ k) D.t ((D.live (kept σ k)).state D.r) ⟨x,hx⟩ (D.ξ x) := by
  have he : kept σ (k+1) = (kept σ k).erase x := by rw [kept,h]
  let L := kept σ k
  have hj := J_narrow ((D.live L).ambient D.r) D.t (D.ξ x) hx
  have hl := L_narrow (D.live L) D.t (D.ξ x) D.r
    (show x ∈ (D.live L).live from hx)
  have heq : narrow ((D.live L).ambient D.r) (D.live L).live = (D.live L).state D.r :=
    D.narrow_live L
  rw [heq] at hl
  rw [D.narrow_live] at hj
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [entry,chain,S45.Sequence.stepJ,h,he,ticket]
    exact hj
  · simp only [entry,chain,S45.Sequence.stepL,h,he,ticket]
    exact hl
  · funext i
    simp only [entry,chain,S45.Sequence.stepLag,he,ticket]
    exact D.lag_drop hx i
  · funext i
    simp only [entry,chain,S45.Sequence.stepRow,he,ticket,Finset.univ_inter]
    exact D.row_drop hx i

end Data
end Anderson.Sweep
