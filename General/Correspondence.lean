module

public import General.Rollback
public import General.Design
public import General.Sequential

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Identification of the screened state with the state of the
committed sweep. This holds simultaneously at all accepted prefixes. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45 AndersonAC.Monitor
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} (T : ∀ j : Block d m g, PreScore j C)
variable (E : ℝ) (r : ℂ) (ω : Sample d m) (D : Data (Torus d m))

structure MatchAt : Prop where
  scale : D.t = initial g m
  values : ∀ x, ω.2 x ∈ tagged (rarity d) → D.ξ x = g * mark x ω
  state : ∀ j, ω ∉ (T j).rejected → ∀ k < width d g,
    stateAt T j E r k (kept (actual T ω) (offset j k)) ω =
      (D.live (kept (actual T ω) (offset j k))).state D.r

theorem matches_all {P : Law} (W : Split P (rarity d))
    (hm : startDepth g ≤ m) (hB : D.B = W.physical d m g ω - (E:ℂ) • 1)
    (hv : D.ξ = fun i => g * W.sample (ω.2 i)) (hr : D.r = fun _ => r)
    (ht : D.t = initial g m) :
    MatchAt T E r ω D := by
  refine ⟨ht,?_,?_⟩
  · intro x hx
    simp [hv,Split.sample,hx,mark]
  · intro j ha k hk
    have hh := state_eq T j E r W hm hk.le ω D hB hv hr ht
    unfold remaining at hh
    rwa [committed_order T j ω ha] at hh

def Deltas (j : Block d m g) (k : ℕ) : Packet (Torus d m) :=
  ∑ l ∈ Finset.range k, D.entry (actual T ω) (offset j l)

theorem failed_zero (hm : startDepth g ≤ m) (j : Block d m g) (hr : ω ∈ (T j).rejected)
    {k : ℕ} (hk : k ≤ width d g) : Deltas T ω D j k = 0 := by
  refine Finset.sum_eq_zero fun l hl => ?_
  exact D.entry_none _ (rejected_skip T j ω hm hr ((Finset.mem_range.mp hl).trans_le hk))

def Checks (M : ∀ j : Block d m g, Design j C) (n : ℕ) :=
  ∀ j k, k ≤ width d g → offset j k ≤ n → (M j).bounds (Deltas T ω D j k)

def Prior (n : ℕ) := ∀ l ≤ n, D.Recorded (actual T ω) l

def Comparison (M : ∀ j : Block d m g, Design j C) : Prop :=
  ∀ j, ω ∉ (T j).rejected → ∀ k < width d g, Prior T ω D (offset j k) →
    let L := kept (actual T ω) (offset j k)
    (M j).localData L ((D.live L).state D.r)

def Transfer (M : ∀ j : Block d m g, Design j C) : Prop :=
  ∀ n < visitCount d m g, Prior T ω D n → Checks T ω D M (n+1) →
    D.Recorded (actual T ω) (n+1)

end Anderson.Scheduling
