module

public import General.ConcreteDecayAdmission
public import General.ConcreteDecayMatrix
public import General.ConcreteContinuationBounds

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Assembly on an arbitrary prefix of the compacted clearing lane.
The analytical changes are used only for operations strictly before the
cut, which allows heat admission to be proved inductively. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT Sweep
open scoped Classical

variable {d m : ℕ} {u t E b C c cP P : ℝ} {r : Torus d m → ℂ}
  {sw : Endpoint (Torus d m)}

namespace Lane

variable (X : Lane d m)

theorem scheduled (a : Fin X.length) : clearingScheduled X.j m := by
  have ha := (Finset.mem_filter.mp (X.anchor_core a)).1
  by_contra h
  simp [core,h] at ha

def Halo (t C : ℝ) : Prop :=
  ∀ x, (overlap (fun a => cube d m (X.anchor a) (200 * radius d t)) x : ℝ) ≤
    C * t ^ (-(d:ℝ) * nu d)

private theorem overlap_sub {ι α β : Type} [Fintype α] [Fintype β]
    (Q : β → Finset ι) (f : α → β) (hf : Function.Injective f) (x : ι) :
    overlap (fun a => Q (f a)) x ≤ overlap Q x :=
  Finset.card_le_card_of_injOn f
    (fun _ ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩)
    hf.injOn

theorem halo_prefix (h : X.Halo t C) (n : Fin (X.length+1)) (x : Torus d m) :
    (overlap (fun a : Fin n.val => cube d m
      (X.anchor (Fin.castLE (Nat.le_of_lt_succ n.isLt) a)) (200 * radius d t)) x : ℝ) ≤
      C * t ^ (-(d:ℝ) * nu d) := by
  refine le_trans (Nat.cast_le.mpr ?_) (h x)
  exact overlap_sub (fun a => cube d m (X.anchor a) (200 * radius d t))
    (Fin.castLE (Nat.le_of_lt_succ n.isLt)) (Fin.castLE_injective _) x

theorem halo_uniform (d : ℕ) (hd : 3 ≤ d) :
    ∃ C₀ ≥ (512:ℝ), ∃ N : ℕ, ∀ {m : ℕ} (X : Lane d m) {u t C : ℝ},
    C₀ ≤ C → u ∈ Set.Ioc (1 / 4 : ℝ) 1 → X.j ≤ m → t = stageScale u X.j m →
    0 < t → t ≤ 1 → N ≤ X.j → X.Halo t C := by
  obtain ⟨C₀,hC₀,N,h⟩ := halo d hd
  refine ⟨C₀,hC₀,N,?_⟩
  intro m X u t C hC hu hj he ht ht1 hN
  subst t
  by_cases hs : clearingScheduled X.j m
  · exact h X hC hu hj ht1 hN hs
  intro x
  have h0 : ∀ a : Fin X.length, False := fun a => hs (X.scheduled a)
  have hc : 0 ≤ C := by linarith
  refine le_trans (b := (0:ℝ)) ?_ (by positivity)
  rw [Nat.cast_nonpos,overlap,Finset.card_eq_zero]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun a _ => h0 a

end Lane

namespace Route

set_option maxHeartbeats 1500000 in
theorem assemble (X : Route d m) (n : Fin (X.lane.length + 1))
    (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1) (hj : X.lane.j ≤ m)
    (he : t = stageScale u X.lane.j m)
    (hcP : 0 < cP) (hC : 512 ≤ C) (hc : 0 < c) (hcc : c ≤ cP)
    (hcr : c ≤ SolS6.localizationRate d cP / 4) (hC' : 4/(3*cP) ≤ C)
    (hP : 1 ≤ P) (ht : 0 < t) (ht1 : t ≤ 1) (hts : t ≤ (cP/4)^2)
    (hb : 0 < b) (hbt : b ≤ t) (hr : ∀ i, cP ≤ (r i).im ∧ ‖r i‖ ≤ C)
    (hw : Positioned X.incoming E t sw r) (ha : Admission sw r t b C c)
    (hinv : S9.allPrincipalInvertible (Potential.grid X.actual) E)
    (hhalf : ∀ a, Fintype.card (Torus d m) ≤ 2 * (X.lane.active a).card)
    (hmetric : ∀ a, SplitSweep.MetricBound (X.lane.active a) t)
    (hcount : ∀ z ∉ X.lane.F, (X.lane.M z).card ≤ heatLimit t)
    (hhalo : X.lane.Halo t C)
    (hchange : ∀ a : Fin X.lane.length, a.castSucc < n →
      HeatChange.Bounds C t (survivorDifference (X.state E t r sw a.castSucc)
        (X.state E t r sw a.succ) t)) :
    ∃ I : AssemblyInput d m n.val t b r, I.C = C ∧ I.c = c ∧ I.P = P ∧
      I.state 0 = sw ∧ I.state (Fin.last n.val) = X.state E t r sw n := by
  have hn := Nat.le_of_lt_succ n.isLt
  let f := Fin.castLE hn
  let g := Fin.castLE (Nat.succ_le_succ hn)
  have hlow : ∀ i, cP ≤ (r i).im := fun i => (hr i).1
  have hp := X.positioned hw ht hcP hlow
  have heq (a : Fin (X.lane.length+1)) :
      (X.state E t r sw a).active = X.lane.active a := (hp a).active
  have hmet (a : Fin (X.lane.length+1)) :
      SplitSweep.MetricBound (X.state E t r sw a).active t := by
    rw [heq]
    exact hmetric a
  have hdiff (a : Fin n.val) :
      (X.state E t r sw (g a.castSucc)).active \ (X.state E t r sw (g a.succ)).active =
        X.lane.change (f a) := by
    rw [heq,heq]
    exact X.lane.diff (f a)
  have hprev (a : Fin n.val) : (f a).castSucc < n := a.isLt
  have hbase : X.state E t r sw (g 0) = sw := X.state_first
  have hend : X.state E t r sw (g (Fin.last n.val)) = X.state E t r sw n := rfl
  refine ⟨{
    state := fun a => X.state E t r sw (g a)
    anchor := fun a => X.lane.anchor (f a)
    C := C
    c := c
    P := P
    Ds := radius d t
    positive := ⟨ht,ht1,hb,hbt,hc,by linarith,by linarith⟩
    scaleRadius := scale_radius d ht hC
    embedded := by rw [he]; exact radius_embedded hd hu hj hm
    damping := fun i => ⟨hcc.trans (hr i).1,(Complex.im_le_norm _).trans (hr i).2,(hr i).2⟩
    physical := fun a => (hp (g a)).damped
    nested := fun a => by rw [heq,heq]; exact X.lane.nested (f a)
    activeCount := fun a => by rw [heq]; exact hhalf (g a)
    distinct := X.lane.distinct.comp (Fin.castLE_injective hn)
    removedNonempty := fun a => by rw [hdiff]; exact X.lane.nonempty (f a)
    removedSize := fun a => by
      rw [hdiff,he]
      rw [he] at hcount ht1
      exact X.lane.change_size hd hu hj ht1 (by linarith) hcount (f a)
    removedLocal := fun a => by
      rw [hdiff,he]
      rw [he] at ht1
      exact X.lane.change_local hd hu hj ht1 (f a)
    haloOverlap := X.lane.halo_prefix hhalo n
    metric := fun a => hmet (g a)
    resolventDecay := fun a => (hp (g a)).resolvent_decay (by omega)
      (hmet (g a)) hcP hlow hC' hc hcr ht ht1
    initialComparison := by rw [hbase]; exact ha.initialComparison
    initialRows := by rw [hbase]; exact ha.initialRows
    initialLag := by rw [hbase]; exact ha.initialLag
    entryChange := fun a => (hchange (f a) (hprev a)).1
    rowChange := fun a => (hchange (f a) (hprev a)).2.1
    totalChange := fun a => (hchange (f a) (hprev a)).2.2
    decay := fun a => (hp (f a).castSucc).change_decay (hp (f a).succ) (X.subset (f a))
      ((hp (f a).castSucc).schur_row (hp (f a).succ) (X.subset (f a))
        (X.unchanged (f a)) (X.terminal_unit hinv _) (X.terminal_unit hinv _))
      (by omega) (hmet _) hcP hlow (by linarith) hc hcr hP ht ht1 hts
  },rfl,rfl,rfl,hbase,hend⟩

end Route
end Anderson.Scheduling.Schedule.Replay.Metric
