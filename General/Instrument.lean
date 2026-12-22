module

public import General.Screen
public import General.Ledger

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A fixed family of linear measurements of the ambient records.
These maps do not depend on the deletion order or on the live set. -/
noncomputable section
namespace Anderson.Sweep
open Matrix AndersonAC AndersonAC.S45 AndersonAC.Monitor
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

inductive Instrument (I : Type) (n D : ℕ) : MonitorKind → Type
  | kernel (R : Finset I) (e : R ⊕ R ↪ Fin D) : Instrument I n D .matrix
  | laplace (e : Fin n ⊕ Fin n ↪ Fin D) : Instrument I n D .matrix
  | lag (w : I) (e : Fin 2 ↪ Fin D) : Instrument I n D .lag
  | row (w : I) (e : Fin 2 ↪ Fin D) : Instrument I n D .row

namespace Instrument

variable {I : Type} [Fintype I] [DecidableEq I] {n D : ℕ} {kind : MonitorKind}
variable (b : Instrument I n D kind) (B : Matrix I (Fin n) ℝ)

def toChannel (L : Finset I) : Channel L (Fin n) D kind :=
  match b with
  | .kernel R e => .kernel R e
  | .laplace e => .laplace e
  | .lag w e => if h : w ∈ L then .lag ⟨w,h⟩ e else .silent _
  | .row w e => if h : w ∈ L then .row ⟨w,h⟩ e else .silent _

def screen (L : Finset I) (A : Form L) : Screen L D kind :=
  ⟨n,Finset.univ,B.submatrix Subtype.val id,A,b.toChannel L⟩

def observe (u : Packet I) : CMat (Fin D) :=
  match b with
  | .kernel R e => ΦJ_a2 R e R (S45.restrict u.1 R)
  | .laplace e => ΦL_a2 e (pullback B u.2.1)
  | .lag w e => ΦS_a2 D e (u.2.2.1 w)
  | .row w e => ΦR_a2 D e (u.2.2.2 w)

theorem observe_zero : b.observe B (0 : Packet I) = 0 := by
  cases b with
  | kernel R e =>
    change ΦJ_a2 R e R 0 = 0
    exact map_zero _
  | laplace e =>
    change ΦL_a2 e (Bᵀ * (0 : RMat I) * B) = 0
    simp
  | lag w e => exact map_zero (ΦS_a2 D e)
  | row w e => exact map_zero (ΦR_a2 D e)

theorem observe_add (u v : Packet I) : b.observe B (u + v) = b.observe B u + b.observe B v := by
  cases b with
  | kernel R e => exact map_add (ΦJ_a2 R e R) (S45.restrict u.1 R) (S45.restrict v.1 R)
  | laplace e =>
    change ΦL_a2 e (Bᵀ * (u.2.1 + v.2.1) * B) = _
    rw [Matrix.mul_add,Matrix.add_mul,map_add]
    rfl
  | lag w e => exact map_add (ΦS_a2 D e) (u.2.2.1 w) (v.2.2.1 w)
  | row w e => exact map_add (ΦR_a2 D e) (u.2.2.2 w) (v.2.2.2 w)

theorem observe_sum {J : Type} (V : Finset J) (f : J → Packet I) :
    b.observe B (∑ i ∈ V, f i) = ∑ i ∈ V, b.observe B (f i) := by
  let h : Packet I →+ CMat (Fin D) := ⟨⟨b.observe B,b.observe_zero B⟩,b.observe_add B⟩
  exact map_sum h f V

end Instrument
end Anderson.Sweep
