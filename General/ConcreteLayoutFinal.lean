module

public import General.ConcreteLayoutPhysical
public import General.ConcreteTraceFinal

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
The last pass discharges its local test from actual, non-rejected
tile jobs. The energy comparison and Fourier coefficient are inherited
from the positioned terminal stage.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Sweep OAI.Anderson AndersonAC Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m : ℕ} {K g : ℝ} (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

theorem inhabited_of_initial {j n₀ : ℕ} {u cP CP cL CL C₀ : ℝ}
    {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}
    (hb : InitialBounds d m n₀ j u cP CP cL CL C₀ s r) : Nonempty ↥s.active := by
  have hp := Fintype.card_pos (α := Torus d m)
  have hc : 0 < s.active.card := Nat.pos_of_mul_pos_left (hp.trans_le hb.2.2.2.2.1)
  exact (Finset.card_pos.mp hc).to_subtype

def FinalCommit (E cP CP cL CL C₀ H J₀ : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    (states W T U J R m ω).pending = ∅ →
    (∀ x, ω ∉ J.event ((m,2),x)) →
    let p := states W T U J R m ω
    ∀ (s : S78.Endpoint (Torus d m)) (r : Torus d m → ℂ),
    Positioned p E (2*height g m) s r →
    ∀ hb : InitialBounds d m (startDepth g) m (factor g) cP CP cL CL C₀ s r,
    let _ := inhabited_of_initial hb
    ∃ (B : StageBoxes d m m g H s.active) (L : TileList B.slots),
      B.Committed W L (Sweep.residual W g E ω s.active (fun i => r i.val)) J₀

variable {W T U J R}
variable {E cP CP cL CL C₀ H J₀ C K₀ t₀ : ℝ}

set_option maxHeartbeats 1500000 in
theorem finalTests_of_commit (hd : 2 ≤ d) (hg : 0 < g) (hs : g ≤ 1/2)
    (hk : d ≤ startDepth g) (hm : 4*startDepth g ≤ m)
    (h : StageBoxes.Constants C cP CP cL CL C₀ K₀ H)
    (hguard : StageBoxes.Guards d C W.inputConstant H J₀ t₀)
    (hsmall : 2*height g m < t₀)
    (hf : ∀ y, S45.neutral y → Data.lattice d m y ≤
       C * S45.power (S45.l1 y) (4/3) * S45.power (S45.l2sq y) (1/3))
    (hcom : FinalCommit W T U J R E cP CP cL CL C₀ H J₀) :
    FinalTests W T U J R E cP CP cL CL C₀ H := by
  have hm' : startDepth g ≤ m := by omega
  have hn : 1 ≤ startDepth g := by omega
  have h1 : g ≤ 1 := by linarith
  have hu := initial_small hg h1 hn hm'
  have hi := (initial_bracket hg h1 hm').1
  have ht : 2 * height g m = level g m m := by
    rw [level,← height_eq hm',two_mul]
  filter_upwards [hcom,tracks W T U J R hd hg hk hm,W.exact_matrix (ranks capacity) d m g]
    with ω hc ht' hM
  intro hp hok p s r hpos hb
  let _ := inhabited_of_initial hb
  obtain ⟨B,L,hcomm⟩ := hc hp hok s r hpos hb
  let M := W.physical d m g ω - (E:ℂ) • 1
  let r' := fun i : s.active => r i.val
  have hsym : M.IsSymm := (W.physical_symm d m g ω).sub (Matrix.isSymm_one.smul _)
  have hH := SolS9.periodicHamiltonian_isHermitian_proof d m (g*P.R) (W.trueConfig d m ω)
  rw [hM] at hH
  have hherm : M.IsHermitian := hH.sub (by simp [Matrix.IsHermitian])
  have he := residual_before (E := E) ht' hp
  change Potential.grid p.V - (E:ℂ) • 1 = before M p.live (residualInput W g ω) (1/2) at he
  rw [← hpos.active] at he
  have hs₀ : Positioned p E (level g m m) s r := ht ▸ hpos
  have hξ : ∀ i : s.active, |residualInput W g ω i| ≤
      W.inputConstant * S45.logFactor (level g m m) ^ 2 * Real.sqrt (level g m m) := by
    rw [← ht]
    exact residual_envelope (W := W) (E := E) (ω := ω) (A := s.active) (r := r') hg hs hm'
  have hhops := SplitSweep.split_hops W ω g E s.active r' (residualInput W g ω)
    (level g m m) (1/2)
  have hreg := StageBoxes.split_regular h (by omega : 1 ≤ d) hg h1 hn hm' le_rfl
    p hs₀ hb hf B M (residualInput W g ω) (1/2) he hsym hherm (by norm_num) hξ hhops
  have hr : B.Regular (Sweep.residual W g E ω s.active r') C W.inputConstant := by
    unfold Sweep.residual
    rw [ht]
    exact hreg
  exact hcomm.local_pass hguard (by omega) hi hu hsmall hr

end Anderson.Scheduling.Schedule.Replay
