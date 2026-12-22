module

public import General.ConcreteLayoutFinal
public import General.ConcreteContinuationLocal

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Run the complete ordinary guard recursion and expose the resulting
ordinary pass in the format needed by the deterministic installation
lemma. Only nonempty tiles require a committed score.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Sweep OAI.Anderson AndersonAC Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j : ℕ} {g E H C K K₀ cP CP cL CL C₀ J₀ t₀ R₀ : ℝ}
variable (W : Split P (rarity d))
variable (T : ∀ j : Block d m g, PreScore j K) (U : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

def OrdinaryCommit (E cP CP cL CL C₀ H J₀ R₀ : ℝ) : Prop :=
  ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
    ∀ j, startDepth g ≤ j → j < m →
    let p := states W T U J R j ω
    let ξ := deltaValue W U J R j ω p
    ∀ (s : S78.Endpoint (Torus d m)) (r : Torus d m → ℂ),
    Positioned p E (level g j m) s r →
    ∀ hb : InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ s r,
    let _ := inhabited_of_initial hb
    (∀ i : s.active, |ξ i| ≤ R₀ * S45.logFactor (level g j m)^2 * Real.sqrt (level g j m)) ∧
    ∃ (B : StageBoxes d m j g H s.active) (L : TileList B.slots),
      B.Committed W L (split (Potential.grid (p.advance g j m ξ).V - (E:ℂ) • 1)
        s.active (fun i => r i.val) ξ (level g j m) (fraction g j m)) J₀

variable {W T U J R}

set_option maxHeartbeats 1500000 in
theorem ordinaryPass_of_commit (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1)
    (hn : 1 ≤ startDepth g) (hj : startDepth g ≤ j) (hm : j ≤ m)
    (h : StageBoxes.Constants C cP CP cL CL C₀ K₀ H)
    (hguard : StageBoxes.Guards d C R₀ H J₀ t₀)
    (hsmall : level g j m < t₀)
    (hf : ∀ y, S45.neutral y → Data.lattice d m y ≤
       C * S45.power (S45.l1 y) (4/3) * S45.power (S45.l2sq y) (1/3))
    {p : Potential (Torus d m)} {s : S78.Endpoint (Torus d m)} {r : Torus d m → ℂ}
    {ξ : Torus d m → ℝ} (hpos : Positioned p E (level g j m) s r)
    (hb : InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ s r)
    (hξ : ∀ i : s.active, |ξ i| ≤ R₀ * S45.logFactor (level g j m)^2 * Real.sqrt (level g j m))
    [Nonempty ↥s.active] {B : StageBoxes d m j g H s.active} {L : TileList B.slots}
    (hcom : B.Committed W L (split (Potential.grid (p.advance g j m ξ).V - (E:ℂ) • 1)
      s.active (fun i => r i.val) ξ (level g j m) (fraction g j m)) J₀) :
    OrdinaryPass p g E H j s r ξ := by
  let V := (p.advance g j m ξ).V
  let M := Potential.grid V - (E:ℂ) • 1
  have hsym : M.IsSymm := (grid_symm V).sub (Matrix.isSymm_one.smul _)
  have hherm : M.IsHermitian := (grid_hermitian V).sub (by simp [Matrix.IsHermitian])
  have hhops : CT.Hops s.active (SolS78.activeSchur M s.active) :=
    CT.schur_hops _ (grid_hopping V E) s.active s.activeᶜ (fun _ hy => Finset.mem_compl.mpr hy)
  have hr := StageBoxes.split_regular h hd hg hs hn hj hm p hpos hb hf B M ξ
    (fraction g j m) (hpos.before ξ) hsym hherm (fraction_bounds hg hj hm) hξ hhops
  have hrec := hcom.records hguard (by omega) (initial_bracket hg hs (hj.trans hm)).1
    (initial_small hg hs hn (hj.trans hm)) hsmall hr
  exact ⟨B.cover,B.site,B.energy,L.sequence,L.length,L.fresh,L.exhausted,hrec⟩

end Anderson.Scheduling.Schedule.Replay
