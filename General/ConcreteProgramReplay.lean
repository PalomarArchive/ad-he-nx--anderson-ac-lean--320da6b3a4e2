module

public import General.ConcreteProgramActions

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Reconstruction of the stages from the preliminary pass, two families
of failure flags and the optional retry and inspection records. The
cardinality estimate below is uniform in every one of these choices. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History Potential
open scoped Classical
set_option maxHeartbeats 1500000

variable {P : Law} {d m : ℕ} {g H Ch : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (U : Anchors d m g)
variable (J : Journal d m)

/-- The inspection log gives the set inspected in the clearing whose
component has the indicated representative. Only the sites inside the
allowed local footprint are used. The auxiliary numerical values are
used exclusively for pending or newly lost sites. -/
structure Record (d m : ℕ) where
  inspect : ℕ → Sample d m → Inspections d m
  read : ∀ j x y, MeasurableSet {ω | y ∈ inspect j ω x}
  replacement : ℕ → Sample d m → Torus d m → ℝ

variable (R : Record d m)

def deltaValue (k : ℕ) (ω : Sample d m) (s : Potential (Torus d m)) (x : Torus d m) : ℝ :=
  if x ∈ s.pending ∪ losses U J k ω then R.replacement k ω x
  else W.reveal.ordinary g (height g m) (k-startDepth g) (ω.2 x).2.2

def middle (k : ℕ) (ω : Sample d m) (s : Potential (Torus d m)) :=
  midway g s k (losses U J k ω) (deltaValue W U J R k ω s)

def commit (g : ℝ) (j : ℕ) (ω : Sample d m) (s : Potential (Torus d m)) :=
  let M := R.inspect j ω
  let F := bad J j ω
  let D := rollback j s.pending s.live M F
  let V := removed j s.pending s.live M F
  let t := s.markPending D s.V
  t.complete (V ∩ s.pending ∪ (V \ s.pending))
    (clearValues W g ω.2 j t (V ∩ s.pending))

def nextState (k : ℕ) (ω : Sample d m) (s : Potential (Torus d m)) :=
  commit W J R g (k+1) ω (middle W U J R k ω s)

theorem committed (hd : 1 ≤ d) (hc : 2 ≤ Ch) (j : ℕ)
    (ω : Sample d m) (s : Potential (Torus d m)) :
    Batch W g ω.2 j (fun i => freshMark Ch (flags T U J) j i ω) s (commit W J R g j ω s)
      (wave j s.pending s.live (R.inspect j ω)) := by
  let M := R.inspect j ω
  let F := bad J j ω
  let D := rollback j s.pending s.live M F
  let V := removed j s.pending s.live M F
  have hh : Batch W g ω.2 j (fun i => freshMark Ch (flags T U J) j i ω)
      s (s.markPending D s.V) (∅ ∪ D) :=
    .failed (.none s) D (rollback_birth T U J hd hc j ω s.pending s.live M)
  have he : V \ s.pending ⊆ (s.markPending D s.V).live \ (s.markPending D s.V).pending :=
    wave_external j s.pending s.live M F
  have hp := hh.passed (V ∩ s.pending) (V \ s.pending) he
  rw [Finset.empty_union] at hp
  rw [← wave_split j s.pending s.live (R.inspect j ω) F]
  exact hp

def step (hd : 2 ≤ d) (hm : 0 < m) (hk : d ≤ startDepth g) (hc : (d:ℝ) ≤ Ch)
    (k : ℕ) (h : startDepth g ≤ k) (ω : Sample d m) (s : Potential (Torus d m)) :
    BatchStep W (flags T U J) ω k s (nextState W U J R k ω s) g Ch where
  lost := losses U J k ω
  ξ := deltaValue W U J R k ω s
  touched := wave (k+1) (middle W U J R k ω s).pending (middle W U J R k ω s).live (R.inspect (k+1) ω)
  birth := losses_birth T U J (by omega) hm hk h hc ω
  run := committed W T U J R (by omega) ((show (2:ℝ) ≤ d by exact_mod_cast hd).trans hc)
    (k+1) ω (middle W U J R k ω s)
  policy := by
    intro hs A x hx
    have hh := wave_core (k+1) A (middle W U J R k ω s).live (R.inspect (k+1) ω) hx
    rw [core,if_pos hs] at hh
    exact hh

theorem step_actual (hd : 2 ≤ d) (hm : 0 < m) (hk : d ≤ startDepth g) (hc : (d:ℝ) ≤ Ch)
    (k : ℕ) (h : startDepth g ≤ k) (ω : Sample d m) (s : Potential (Torus d m)) :
    (step W T U J R hd hm hk hc k h ω s).actual := by
  intro i _ hp hl
  change i ∉ losses U J k ω at hl
  change deltaValue W U J R k ω s i = _
  rw [deltaValue,if_neg (Finset.notMem_union.mpr ⟨hp,hl⟩)]

/-- Use the first state as a constant extension to early stages. -/
def states : States d m
  | 0, ω => firstState T ω
  | k+1, ω => if startDepth g ≤ k then nextState W U J R k ω (states k ω)
    else firstState T ω

theorem states_first (ω : Sample d m) :
    states W T U J R (startDepth g) ω = firstState T ω := by
  generalize he : startDepth g = n
  cases n with
  | zero => rfl
  | succ k => rw [states,if_neg (by omega)]

theorem states_next {k : ℕ} (h : startDepth g ≤ k) (ω : Sample d m) :
    states W T U J R (k+1) ω = nextState W U J R k ω (states W T U J R k ω) := by
  rw [states,if_pos h]

def action (hd : 2 ≤ d) (hm : 0 < m) (hk : d ≤ startDepth g) (hc : (d:ℝ) ≤ Ch)
    (k : ℕ) (h : startDepth g ≤ k) (ω : Sample d m) :
    BatchStep W (flags T U J) ω k (states W T U J R k ω) (states W T U J R (k+1) ω) g Ch :=
  (states_next W T U J R h ω).symm ▸ step W T U J R hd hm hk hc k h ω (states W T U J R k ω)

theorem actual_cast {ω : Sample d m} {k : ℕ} {s t t' : Potential (Torus d m)}
    (he : t = t') (b : BatchStep W (flags T U J) ω k s t g Ch) (h : b.actual) :
    (he ▸ b : BatchStep W (flags T U J) ω k s t' g Ch).actual := by
  subst t'
  exact h

theorem action_actual (hd : 2 ≤ d) (hm : 0 < m) (hk : d ≤ startDepth g) (hc : (d:ℝ) ≤ Ch)
    (k : ℕ) (h : startDepth g ≤ k) (ω : Sample d m) :
    (action W T U J R hd hm hk hc k h ω).actual :=
  actual_cast W T U J (states_next W T U J R h ω).symm _
    (step_actual W T U J R hd hm hk hc k h ω _)

theorem tracks (hd : 2 ≤ d) (hg : 0 < g) (hk : d ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) :
    ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m),
      Potential.Tracks W g ω.2 m (states W T U J R m ω) := by
  refine ae_of_all _ fun ω => tracked_history W T ω hg (by omega)
    (fun j => states W T U J R j ω) (states_first W T U J R ω) ?_ m (by omega) le_rfl
  intro j hj _
  exact (action W T U J R hd (by omega) hk (show (d:ℝ) ≤ d from le_rfl) j hj ω).phase
    (action_actual W T U J R hd (by omega) hk le_rfl j hj ω)

theorem removed_union (V A : Sites d m) : V ∩ A ∪ (V \ A) = V := by
  ext i
  simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

theorem live_next (j : ℕ) (ω : Sample d m) (s : Potential (Torus d m)) :
    (nextState W U J R j ω s).live =
      s.live \ removed (j+1) (s.pending ∪ (losses U J j ω ∩ s.live)) s.live
        (R.inspect (j+1) ω) (bad J (j+1) ω) := by
  simp only [nextState,commit,Potential.complete,Potential.markPending,removed_union]
  rfl

theorem lost_bound (hd : 2 ≤ d) (hk : d ≤ startDepth g)
    {k : ℕ} (h : startDepth g ≤ k) (hm : k < m) (ω : Sample d m) :
    4^(k+1) * ((states W T U J R k ω).live.card -
      (states W T U J R (k+1) ω).live.card) ≤ Fintype.card (Torus d m) := by
  rw [states_next W T U J R h,live_next]
  let L := (states W T U J R k ω).live
  let A := (states W T U J R k ω).pending ∪ (losses U J k ω ∩ L)
  let M := R.inspect (k+1) ω
  let D := removed (k+1) A L M (bad J (k+1) ω)
  have he : D ⊆ zone A (k+1) := Finset.sdiff_subset.trans (wave_sub _ _ _ _)
  have hh : L.card - (L \ D).card ≤ D.card :=
    Nat.sub_le_iff_le_add.mpr (by rw [add_comm]; exact Finset.card_le_card_sdiff_add_card)
  exact (Nat.mul_le_mul_left _ (hh.trans (Finset.card_le_card he))).trans
    (zone_size A (k+1) hd (by omega) hm)

/-- Telescoping 4^(-j) costs. The initial pass removes at most 1/8
of the sites. Even allowing every inspection at every scale to commit,
the surviving fraction is at least 1/2. -/
theorem live_half (hd : 2 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hk : d ≤ startDepth g)
    (hm : 4 * startDepth g ≤ m) (ω : Sample d m) :
    Fintype.card (Torus d m) ≤ 2 * (states W T U J R m ω).live.card := by
  let N := Fintype.card (Torus d m)
  let a := fun k => (states W T U J R k ω).live.card
  have h (k : ℕ) (h₁ : startDepth g ≤ k) (h₂ : k ≤ m) :
      4^k*N + 2*N ≤ 2*4^k*a k := by
    induction k,h₁ using Nat.le_induction with
    | base =>
      have hn : 2 ≤ startDepth g := by omega
      have hh := (prefix_bounds ω (numerics T ω) (by omega) hg hs hn hm
        (visitCount d m g) le_rfl).2.1
      change 8 * ((firstState T ω).liveᶜ).card ≤ N at hh
      have hc := Finset.card_add_card_compl (firstState T ω).live
      change (firstState T ω).live.card + _ = N at hc
      have ha : a (startDepth g) = (firstState T ω).live.card := by
        unfold a
        rw [states_first]
      have hN : 4 * N ≤ 4 ^ startDepth g * N :=
        Nat.mul_le_mul_right _ (by
          simpa using Nat.pow_le_pow_right (n := 4) (by decide) (show 1 ≤ startDepth g by omega))
      have hb : 3 * N ≤ 4 * a (startDepth g) := by omega
      have hu := Nat.mul_le_mul_left (4^startDepth g) hb
      nlinarith
    | succ k h₁ ih =>
      have hl := lost_bound W T U J R hd hk h₁ h₂ ω
      change 4^(k+1) * (a k - a (k+1)) ≤ N at hl
      have hu := Nat.mul_le_mul_left (4^(k+1)) (show a k ≤ a k - a (k+1) + a (k+1) by omega)
      have hp := ih (by omega)
      rw [pow_succ] at hl hu ⊢
      rw [mul_add] at hu
      nlinarith
  have hfin := h m (by omega) le_rfl
  exact Nat.le_of_mul_le_mul_left
    (by change 4^m*N ≤ 4^m*(2*a m); nlinarith) (by positivity : 0 < (4:ℕ)^m)

end Anderson.Scheduling.Schedule.Replay
