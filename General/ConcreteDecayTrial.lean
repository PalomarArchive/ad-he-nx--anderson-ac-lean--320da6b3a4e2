module

public import General.ConcreteDecayCT
public import General.ConcreteDecayRange
public import AndersonAC.AgentS78Geo.TrialSchur
public import AndersonAC.AgentS78Geo.Scale
public import AndersonAC.AgentS78Geo.Lattice

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Geometry of one clearing trial. Adapted from Yao Xu, AgentS78Geo/
Initial, Geo and AgentS78/Construction/ClearingTrialH (Apache-2.0).
The old terminals can include the initial tag pass, earlier clearing
waves and all previously committed groups of the current wave. -/
noncomputable section
namespace Anderson.Scheduling.CT
open AndersonAC AndersonAC.S78 AndersonAC.S6 AndersonAC.AgentS78Geo
open scoped Matrix

variable {Ω : Type} [MeasurableSpace Ω] {d m j : ℕ} {L : Finset (Torus d m)}
  {B : Finset L} {t c K : ℝ} {r : Ω → L → ℂ} {g0 : Ω → Matrix L L ℂ}
  {order : L ≃ Fin (Fintype.card L)}

/-- At the start of a heat trial the hopping part is determined by the
initial inverse. The strict positive imaginary part ensures uniqueness. -/
theorem trial_hops (q : StoppedTrial (Ω := Ω) B t r g0 order)
    (ht : 0 < t) (hc : 0 < c) (hr : ∀ ω i, c ≤ (r ω i).im)
    (S : Ω → S45.CMat L) (hS : ∀ ω, Hops L (S ω))
    (hG : ∀ ω, g0 ω = (S ω - Matrix.diagonal (fun i => (t:ℂ) * r ω i))⁻¹)
    (ω : Ω) (i k : {i // i ∈ (q.state 0 ω).active})
    (hne : (q.state 0 ω).M i k ≠ hopMatrix d m i.val.val k.val.val) :
    terminalDistance (nnGraph d m) Lᶜ i.val.val k.val.val = 0 := by
  by_cases hik : i = k
  · subst k
    exact terminalDistance_self _ _ _
  have huniv := q.initial_active ω
  let e : {i // i ∈ (q.state 0 ω).active} ≃ L :=
    { toFun := fun a => a.val
      invFun := fun b => ⟨b,by rw [huniv]; exact Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let A := S ω - Matrix.diagonal (fun i => (t:ℂ) * r ω i)
  let D := dampedMatrix (q.state 0 ω).M t (fun a : {i // i ∈ (q.state 0 ω).active} => r ω a)
  have he : D⁻¹ = (A.submatrix e e)⁻¹ := by
    rw [Matrix.inv_submatrix_equiv]
    ext a b
    change D⁻¹ a b = A⁻¹ a.val b.val
    have hh := q.initial_inverse ω a b
    rw [hG] at hh
    exact hh
  have hd : IsUnit D.det := damped_isUnit _ (q.state 0 ω).symmetric _ _ ht hc _
    (fun a => hr ω a.val)
  have ha : IsUnit (A.submatrix e e).det := by
    rw [← Matrix.isUnit_nonsing_inv_det_iff,← he,Matrix.isUnit_nonsing_inv_det_iff]
    exact hd
  have he' : D = A.submatrix e e := by
    rw [← Matrix.nonsing_inv_nonsing_inv D hd,he,Matrix.nonsing_inv_nonsing_inv _ ha]
  have hentry : (↑((q.state 0 ω).M i k) : ℂ) = S ω i.val k.val := by
    have h := congrFun (congrFun he' i) k
    have hne' : i.val ≠ k.val := fun h => hik (Subtype.ext h)
    simpa only [D,A,e,dampedMatrix,Matrix.sub_apply,Matrix.map_apply,Matrix.smul_apply,
      Matrix.submatrix_apply,Equiv.coe_fn_mk,Matrix.diagonal_apply_ne _ hik,
      Matrix.diagonal_apply_ne _ hne',smul_zero,sub_zero] using h
  exact hS ω i.val k.val (fun heq => hne (Complex.ofReal_injective (hentry.trans heq)))

def physicalDist (L : Finset (Torus d m)) (x y : L) := physicalDistance d m x.val y.val

def collapsed (q : StoppedTrial (Ω := Ω) B t r g0 order) :=
  trialCollapsed q (nnGraph d m) (fun i : L => i.val) Lᶜ

def LocalMetric (q : StoppedTrial (Ω := Ω) B t r g0 order) (j : ℕ) : Prop :=
  ∀ k ω, k ≤ q.stop ω →
    (∀ l < k, distanceToCore (physicalDist L) B (q.pivot l ω) < inspectionRadius j / 2) →
    ∀ x y, physicalDist L x y / 2 - t ^ (-(103 / 100 : ℝ)) ≤ collapsed q k ω x y

structure PhysicalTrial (q : StoppedTrial (Ω := Ω) B t r g0 order) (c K : ℝ) : Prop where
  broad : ∀ ω, BroadBounds c K (r ω)
  start : ∃ S : Ω → S45.CMat L, (∀ ω, Hops L (S ω)) ∧
    ∀ ω, g0 ω = (S ω - Matrix.diagonal (fun i => (t:ℂ) * r ω i))⁻¹

variable {q : StoppedTrial (Ω := Ω) B t r g0 order}

theorem PhysicalTrial.exterior (hp : PhysicalTrial q c K) (hm : 0 < m)
    (hc : 0 < c) (ht : 0 < t) (k : ℕ) (ω : Ω) (hk : k ≤ q.stop ω) :
    ∃ H, ExteriorGeometry d (fun i => max (distanceToCore (collapsed q k ω) B i - 1) 0)
      H (trialCross t (r ω) (q.state k ω)) t (r ω) := by
  obtain ⟨S,hS,hG⟩ := hp.start
  have hr : ∀ ω i, c ≤ (r ω i).im := fun ω i => ((hp.broad ω).2 i).2.1
  have hconn : (nnGraph d m).Connected := SolS78.nnGraph_connected_proof
  exact ⟨_,trial_exteriorGeometry q hconn (fun i : L => i.val) Subtype.val_injective Lᶜ
    (hopMatrix d m) (fun a b => hopMatrix_symm.apply b a) (hopMatrix_abs_le hm)
    (fun _ _ h => hopMatrix_adj h) d nnGraph_degree_le (trial_hops q ht hc hr S hS hG)
    c hc hr ht k ω hk⟩

/-- All inspected sites are local, including those on a branch that
will ultimately roll back. No assumptions on the residual laws enter. -/
theorem PhysicalTrial.pivots (hp : PhysicalTrial q c K) (hm : 0 < m)
    (hc : 0 < c) (ht : 0 < t) (hs : t < pivotScale d c K)
    (hell : (1 / 256) * t ^ (-4 : ℤ) ≤ inspectionRadius j)
    (hmet : LocalMetric q j) :
    ∀ k ω, k < q.stop ω →
      distanceToCore (physicalDist L) B (q.pivot k ω) < inspectionRadius j / 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ω hk
    have hprior : ∀ l < k, distanceToCore (physicalDist L) B (q.pivot l ω) <
        inspectionRadius j / 2 := fun l hl => ih l hl ω (by omega)
    exact pivot_near q _ _ ht hs hell k ω hk (hp.broad ω) (hmet k ω hk.le hprior)
      (hp.exterior hm hc ht k ω hk.le)

theorem PhysicalTrial.decay (hp : PhysicalTrial q c K) (hm : 0 < m)
    (hc : 0 < c) (ht : 0 < t) (ht1 : t ≤ 1) (k : ℕ) (ω : Ω) (hk : k ≤ q.stop ω)
    (i j : {i // i ∈ (q.state k ω).active}) :
    ‖scaledInverse t (trialInverse t (r ω) (q.state k ω)) i j‖ ≤
      (4 / (3 * c)) / Real.sqrt t *
        Real.exp (-(SolS6.localizationRate d c) * t * collapsed q k ω i j) := by
  obtain ⟨S,hS,hG⟩ := hp.start
  have hr : ∀ ω i, c ≤ (r ω i).im := fun ω i => ((hp.broad ω).2 i).2.1
  have hconn : (nnGraph d m).Connected := SolS78.nnGraph_connected_proof
  exact trial_resolvent_decay q hconn (fun i : L => i.val) Subtype.val_injective Lᶜ
    (hopMatrix d m) (fun a b => hopMatrix_symm.apply b a) (hopMatrix_abs_le hm)
    (fun _ _ h => hopMatrix_adj h) d nnGraph_degree_le (trial_hops q ht hc hr S hS hG)
    c hc hr ht ht1 k ω hk i j

end Anderson.Scheduling.CT
