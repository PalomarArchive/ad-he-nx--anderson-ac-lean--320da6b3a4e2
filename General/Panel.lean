module

public import General.Screen
public import General.FiniteSwitch
public import General.VisibleState
public import General.PreLaw

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A deterministic family of local monitors. A slot in a provisional
tile is enabled exactly when all the numerical guards hold before its
rank is consumed. The tag and the choice of site have separate roles. -/
noncomputable section
namespace Anderson.Scheduling
open Split Sweep OAI.Anderson MeasureTheory Set AndersonAC AndersonAC.S45 AndersonAC.Monitor
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} {g C : ℝ} {j : Block d m g}

structure Panel (j : Block d m g) (C : ℝ) where
  s : ℕ
  dim : Fin s → ℕ
  kind : Fin s → MonitorKind
  dimensions : (∑ i, (dim i : ℝ)) ≤ C * (width d g : ℝ)
  view : ∀ i : Fin s, ∀ L : Finset (Torus d m), Screen L (dim i) (kind i)

namespace Panel
variable (M : Panel j C) (T : ∀ a : Block d m g, PreScore a C) (E : ℝ) (r : ℂ)

def tests (L : Finset (Torus d m)) (s : S45.State L) : Prop :=
  ∀ i, (M.view i L).test (initial g m) C (pull L (Data.lattice d m))
    (pull L (Data.coarse d m (initial g m))) s

def safeAt (k : ℕ) (ω : Sample d m) : Prop :=
  (k < width d g ∧ ω ∉ preTag m g j.val) ∧ M.tests (remaining T j k ω) (stateAt T j E r k _ ω)

def drive (k : ℕ) (ω : Sample d m) : Bool :=
  if M.safeAt T E r k ω then true else false

def enabled (j : Block d m g) (ω : Sample d m) (x : SiteNum d m) : Prop :=
  home g (location d m x) = j ∧ ω.2 (location d m x) ∈ tagged (rarity d)

def read (i : Fin M.s) (k : ℕ) (ω : Sample d m) (x : SiteNum d m) (z : ℝ) :
    CMat (Fin (M.dim i)) :=
  if k < width d g then
    (M.view i (remaining T j k ω)).value (initial g m)
      (stateAt T j E r k _ ω) (location d m x) (enabled j ω x) z
  else 0

theorem drive_iff (k : ℕ) (ω : Sample d m) :
    M.drive T E r k ω = true ↔ M.safeAt T E r k ω := by simp [drive]

theorem drive_known (hm : startDepth g ≤ m) {k : ℕ} (hk : k < width d g) :
    @Measurable _ Bool (atSlot j k) ⊤ (M.drive T E r k) := by
  letI : MeasurableSpace (Sample d m) := atSlot j k
  have hh : MeasurableSet (preTag m g j.val) :=
    (atSlot j).mono (Nat.zero_le k) _ ((tileOrder j).tag_test_known (location d m).toEmbedding _ _)
  have hl : ∀ L, MeasurableSet {ω | remaining T j k ω = L} :=
    finset_known (l := remaining T j k) (fun x => used_known T j hm hk.le x)
  apply bool_of_predicate (p := M.safeAt T E r k)
  apply ((formula_const (k < width d g)).inter hh.compl).inter
  refine switch_predicate (p := fun L ω => M.tests L (stateAt T j E r k L ω)) hl ?_
  intro L
  simp only [tests,setOf_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact (M.view i L).test_known _ _ _ _ (state_measurable T j E r hm hk.le L)
    (r := fun _ => r) (fun _ => rfl)

theorem read_known (hm : startDepth g ≤ m) (i : Fin M.s) (k : ℕ) (x : SiteNum d m) :
    @StronglyMeasurable ((Sample d m) × ℝ) (CMat (Fin (M.dim i))) _
      ((atSlot j k).prod (borel ℝ)) (fun a => M.read T E r i k a.1 x a.2) := by
  letI : MeasurableSpace (Sample d m) := atSlot j k
  by_cases hk : k < width d g
  · have hl : ∀ L, MeasurableSet {ω | remaining T j k ω = L} :=
      finset_known (l := remaining T j k) (fun y => used_known T j hm hk.le y)
    have htag : MeasurableSet {ω : Sample d m | enabled j ω x} :=
      (formula_const _).inter (tag_known j k (location d m x))
    simp only [read,if_pos hk]
    refine switch_values (l := fun a : Sample d m × ℝ => remaining T j k a.1)
      (f := fun L a => (M.view i L).value (initial g m) (stateAt T j E r k L a.1)
        (location d m x) (enabled j a.1 x) a.2)
      (fun L => (hl L).preimage measurable_fst) ?_
    intro L
    have hs := state_measurable T j E r hm hk.le L
    have h : StateMeas (fun a : Sample d m × ℝ => stateAt T j E r k L a.1) :=
      ⟨hs.g.comp measurable_fst,hs.r.comp measurable_fst⟩
    exact (M.view i L).measurable _ h _ (p := fun a => enabled j a.1 x)
      (htag.preimage measurable_fst) measurable_snd
  · simp only [read,if_neg hk]
    exact stronglyMeasurable_const

end Panel
end Anderson.Scheduling
