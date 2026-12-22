module

public import General.ConcreteProgramRepair
public import General.ConcreteDecayClearing
public import General.OpenStreams

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! A concrete stopped-trial input on one branch of a clearing lane.
The proof of locality uses the prefix of commits, before the current
trial starts. Thus entry freshness is needed only for live unmarked
sites. Inspecting the residual at a pivot can be adaptive. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay
open MeasureTheory Scales Split Set AndersonAC AndersonAC.S78 History CT
open scoped ENNReal Classical
set_option maxHeartbeats 1500000

variable {P : Law} {d m j : ℕ} {g H c K : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (V : Anchors d m g)
    (J : Journal d m) (R : Record d m)
variable {U A L F : Sites d m} {M : Inspections d m} {B : Finset U} {z : Torus d m}
    {r : Sample d m → U → ℂ} {G : Sample d m → Matrix U U ℂ}
    {order : U ≃ Fin (Fintype.card U)}

theorem Metric.Prefix.coreBound
    (p : Metric.Prefix A L M F z j U B (level g j m))
    (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hj : startDepth g ≤ j) :
    1 ≤ B.card ∧ (B.card:ℝ) ≤ S6.coreCap d (level g j m) := by
  refine ⟨p.nonempty.card_pos,?_⟩
  have hb : B.card ≤ Snapshot.cutoff d j m := by
    refine le_trans ?_ (Metric.group_size j A z)
    exact Finset.card_le_card_of_injOn (fun x : U => x.val)
      (fun x h => (p.chosen x).mp h) (fun _ _ _ _ he => Subtype.ext he)
  have he : S6.nu d = nu d := by
    have : (d:ℝ) ≠ 0 := by positivity
    unfold S6.nu S6.delta nu S78.delta
    field_simp
  rw [S6.coreCap,he]
  refine (Nat.cast_le.mpr hb).trans ((Nat.floor_le (by unfold stageScale; positivity :
    0 ≤ stageScale 1 j m ^ (-nu d))).trans ?_)
  refine Real.rpow_le_rpow_of_nonpos (level_pos hg _ _) ?_ (neg_nonpos.mpr (nu_range hd).1.le)
  rw [level_formula hj]
  have hf := (factor_range hg hs).2
  exact add_le_add (div_le_div_of_nonneg_right hf (by positivity))
    (div_le_div_of_nonneg_right hf (by positivity))

def trialBudget (C c K : ℝ) (d : ℕ) (t : ℝ) :=
  max (max (2^d:ℝ) (4 / (3*c))) (max (max 4 K) (loss C t))

def liveAccess (g : ℝ) (j : ℕ) (U A : Sites d m) (x : Torus d m) (n : ℕ) : Prop :=
  x ∈ U ∧ x ∉ A ∧ n = j - startDepth g

def liveSite (U : Sites d m) : U ↪ Torus d m := Function.Embedding.subtype _

variable (q : S6.StoppedTrial B (level g (j+1) m) r G order)
variable (D : Set (Sample d m))

/-- The state snapshot and the inspected sites are needed to identify the
local mask. The inverse supplied by q must come from a physical matrix. -/
structure TrialEntry (i : ℕ) (z : Torus d m) (c K : ℝ) : Prop where
  start : PhysicalTrial q c K
  witness : ∃ (ω : Sample d m) (M : Inspections d m) (F : Sites d m) (A A' : Sites d m),
    ω ∈ D ∧ A = (middle W V J R j ω (states W T V J R j ω)).pending ∧
    Metric.Prefix A (states W T V J R j ω).live M F z (j+1) U B (level g (j+1) m) ∧
    (∀ x : U, x.val ∉ A →
      S6.distanceToCore (physicalDist U) B x < inspectionRadius (j+1) / 2 → x.val ∉ A') ∧
    q.history 0 = info g i (liveAccess g (j+1) U A')
  queries : ∀ k, q.history (k+1) ≤ q.history k ⊔ MeasurableSpace.comap
    (fun ω => W.reveal.clearing g (j+1-startDepth g) (seeds (q.pivot k ω).val ω)) (borel ℝ)
  values : ∀ᵐ ω ∂W.random (ranks capacity) (Torus d m), ω ∈ D → ∀ k, k < q.stop ω →
    q.residual k ω = W.reveal.clearing g (j+1-startDepth g) (seeds (q.pivot k ω).val ω)
  bounded : ∀ k ω, |q.residual k ω| ≤ loss W.C (level g (j+1) m) * Real.sqrt (level g (j+1) m)
  visible : MeasurableSet[q.history 0] D
  earlier : ∀ l < i, MeasurableSet[q.history 0] (D ∩ J.event (decode d m l))

variable {W T V J R q D} {i : ℕ}

theorem TrialEntry.localInput
    (E : TrialEntry W T V J R q D i z c K)
    (hp : 0 < (W.random (ranks capacity) _).real D)
    (hcount : ∀ ω, CountBound J R g ω)
    (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1/2) (hn : 9 ≤ startDepth g)
    (hm : 4*startDepth g ≤ m) (hj : startDepth g ≤ j) (hj' : 2*(j+1) ≤ m)
    (h : initial g m ≤ Metric.smallLevel) (hc : 0 < c)
    (ht : level g (j+1) m < pivotScale d c K) :
    1 ≤ B.card ∧ (B.card:ℝ) ≤ S6.coreCap d (level g (j+1) m) ∧
    S6.TrialLocalInput q (W.conditioned (ranks capacity) D) d (SolS6.localizationRate d c)
      (trialBudget W.C c K d (level g (j+1) m)) 9
      (physicalDist U) (collapsed q) (inspectionRadius (j+1)) := by
  obtain ⟨ω,M,F,A,A',_,_,p,exclude,hist⟩ := E.witness
  have hs' : g ≤ 1 := by linarith
  obtain ⟨h₁,h₂⟩ := p.coreBound hd hg hs' (by omega)
  refine ⟨h₁,h₂,?_⟩
  have hold := states_metric_strong W T V J R hd hg hs' (by omega) hm h ω (hcount ω) hj (by omega)
  have hreads : Query.Repaired W q (liveSite U) D (ranks capacity) := by
    refine ⟨E.queries,E.values,E.bounded,?_⟩
    intro k s _ hk X hX
    obtain ⟨hnear,hnot⟩ := p.locality q hd hg hs' (by omega) hj (by omega) h hc ht
      E.start hold k s hk
    have hXD := hX.inter E.visible
    rw [hist] at hXD
    exact hXD.2.1 _ _ ⟨(q.pivot k s).property,exclude _ hnot hnear,rfl⟩
  refine hreads.localInput (ranks capacity) hp hg hs (by omega) hj' ?_ ?_ ?_
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact p.geometry q hd hg hs' hn hj (by omega) h hc le_rfl
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) E.start hold

theorem TrialEntry.past (E : TrialEntry W T V J R q D i z c K)
    (hd : 1 ≤ d) (hn : 1 ≤ startDepth g) (hm : startDepth g ≤ m)
    {X : Set (Sample d m)} (hx : MeasurableSet[(J.process g).history i] X) :
    MeasurableSet[q.history 0] (D ∩ X) := by
  refine J.past_on_branch g i E.visible ?_ E.earlier hx
  obtain ⟨ω,M,F,A,A',_,_,_,_,hist⟩ := E.witness
  rw [hist]
  exact info.start hd hn hm _

end Anderson.Scheduling.Schedule.Replay
