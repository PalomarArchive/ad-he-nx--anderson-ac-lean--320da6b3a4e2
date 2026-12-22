module

public import General.ConcreteLayoutCommit
public import General.ConcreteContinuationFourier
public import General.ConcreteTraceOrdinary
public import General.ConcreteTraceEntrance
public import General.ConcreteTracePosition

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-!
Physical closing of the monitored tile recursion. The same guard is
used for ordinary and terminal split sweeps. The kernel comparison
uses the actual nearest-neighbor energy of the layout, and Fourier
control uses the initial sharp inverse inequality.
-/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.StageBoxes
open AndersonAC AndersonAC.S78 AndersonAC.S45 Scales Split Sweep
open AndersonAC.Monitor MeasureTheory Set Seeds
open AndersonAC.AgentS45.NoReserve.Trace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {P : Law} {d m j : ℕ} {g H C E R J : ℝ} {S : Finset (Torus d m)}
variable (B : StageBoxes d m j g H S) (D : SplitSweep ↥S)

structure Regular (C R : ℝ) : Prop where
  scale : D.t = level g j m
  physical : D.Physical C
  fraction : D.θ ≤ 5/8
  start : D.Start
  fourier : D.Fourier C (pull S (Data.lattice d m))
  rows : ∀ i, (D.base Finset.univ).fourthRow D.t Finset.univ i ≤ rowCap D.t
  input : ∀ i, |D.ξ i| ≤ R * logFactor D.t ^ 2 * Real.sqrt D.t
  hops : CT.Hops S D.S
  metric : SplitSweep.MetricBound S D.t
  comparable : formComparable (qform (D.lifted.D D.t))
    (S45.spatialEnergy B.cover.site (initial g m * D.t) B.cover.energy) H

theorem energy_nonnegative (v : Torus d m → ℝ) : 0 ≤ B.cover.energy v := by
  rw [B.energy,S78.gradientEnergy]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => by split <;> positivity)

def Guards (d : ℕ) (C R H J t₀ : ℝ) : Prop :=
  ∀ {g : ℝ} {j m : ℕ} {S : Finset (Torus d m)} [Nonempty ↥S]
    (B : StageBoxes d m j g H S) (D : SplitSweep ↥S) (L : TileList B.slots),
    0 < m → 0 < initial g m → initial g m ≤ 1 → D.t < t₀ → B.Regular D C R →
    ∀ n ≤ L.length, (∀ k ≤ n, B.Verified L D k) → B.Guard L D J n

set_option maxHeartbeats 1300000 in
theorem guards (d : ℕ) (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ B₀ ≥ (1:ℝ), ∀ H ≥ B₀, ∃ K ≥ 10*H, ∀ J ≥ K, ∃ t₀ > 0, Guards d C R H J t₀ := by
  obtain ⟨A,hA,hpass⟩ := SplitSweep.screen_of_local d hC hR
  obtain ⟨B,_,hfar⟩ := SplitSweep.Physical.port_far_bound d hC
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro H hH
  obtain ⟨ha,hb⟩ := max_le_iff.mp hH
  obtain ⟨K,_,hk⟩ := hpass H ha
  refine ⟨max (10*H) K,le_max_left _ _,?_⟩
  intro J hJ
  obtain ⟨t₀,ht₀,ht⟩ := hk J (max_le_iff.mp hJ).2
  refine ⟨t₀,ht₀,?_⟩
  intro g j m S _ G D L hm hi hu hs hr n hn hprev
  rcases D with ⟨M,r,ξ,t,θ⟩
  have he : t = level g j m := hr.scale
  subst t
  let D : SplitSweep ↥S := ⟨M,r,ξ,level g j m,θ⟩
  have hinj : Function.Injective (fun i => G.cover.site (i,false)) := by
    rw [G.site]
    exact Subtype.val_injective
  exact ht _ _ D (dist := SplitSweep.onSites S) G.cover (pull S (Data.lattice d m))
    hr.physical hs (mul_pos hi G.positive) (mul_le_of_le_one_left G.positive.le hu)
    hr.fraction hr.start hr.fourier hr.rows hr.input G.shell
    (hfar H hb hr.physical hm G.unit hr.hops hr.metric)
    hinj hr.comparable G.energy_nonnegative L.sequence n
    (fun l hl => L.fresh l (hl.trans_le hn)) hprev

variable {B D} {t₀ : ℝ} {W : Split P (rarity d)}

theorem Committed.records [Nonempty ↥S] {L : TileList B.slots}
    (h : B.Committed W L D J) (hg : Guards d C R H J t₀)
    (hm : 0 < m) (hi : 0 < initial g m) (hu : initial g m ≤ 1) (hs : D.t < t₀)
    (hr : B.Regular D C R) : ∀ n ≤ L.length, B.Verified L D n :=
  h.verified hr.physical hr.scale (hg B D L hm hi hu hs hr)

theorem Committed.local_pass [Nonempty ↥S] {L : TileList B.slots}
    (h : B.Committed W L D J) (hg : Guards d C R H J t₀)
    (hm : 0 < m) (hi : 0 < initial g m) (hu : initial g m ≤ 1) (hs : D.t < t₀)
    (hr : B.Regular D C R) : D.LocalPass (SplitSweep.onSites S) H :=
  h.pass hr.physical hr.scale (hg B D L hm hi hu hs hr)

variable {cP CP cL CL C₀ K : ℝ}

structure Constants (C cP CP cL CL C₀ K H : ℝ) : Prop where
  large : 2 ≤ C
  mass : 0 < cP
  lower : 0 < cL
  upper : 0 ≤ CL
  bound : 0 < C₀
  p : CP ≤ C
  inv : 1/C ≤ cP
  l : CL ≤ C
  norm : max C₀ CL ≤ K
  norm' : (min cL (1 / (2 * (CP * CP))) / 2)⁻¹ ≤ K
  one : 1 ≤ K
  room : 4*(K+C^2) ≤ H

set_option maxHeartbeats 1800000 in
theorem split_regular (h : Constants C cP CP cL CL C₀ K H) (hd : 1 ≤ d)
    (hg : 0 < g) (hs : g ≤ 1) (hn : 1 ≤ startDepth g) (hj : startDepth g ≤ j)
    (hm : j ≤ m) (p : Potential (Torus d m)) {s : S78.Endpoint (Torus d m)}
    {r : Torus d m → ℂ} (hpos : Positioned p E (level g j m) s r)
    (hb : InitialBounds d m (startDepth g) j (factor g) cP CP cL CL C₀ s r)
    (hf : ∀ y, S45.neutral y → Data.lattice d m y ≤
       C * power (l1 y) (4/3) * power (l2sq y) (1/3))
    (G : StageBoxes d m j g H s.active)
    (M : CMat (Torus d m)) (ξ : Torus d m → ℝ) (θ : ℝ)
    (hm₀ : Potential.grid p.V - (E:ℂ) • 1 = before M s.active ξ θ)
    (hsym : M.IsSymm) (hherm : M.IsHermitian) (hθ : 1/4 ≤ θ ∧ θ ≤ 5/8)
    (hξ : ∀ i : s.active, |ξ i| ≤ R * logFactor (level g j m) ^ 2 * Real.sqrt (level g j m))
    (hhops : CT.Hops s.active (SolS78.activeSchur M s.active)) :
    G.Regular (split M s.active (fun i => r i.val) ξ (level g j m) θ) C R := by
  have hu : factor g ∈ Set.Ioc (1/4:ℝ) 1 := factor_range hg hs
  have hj' := hn.trans hj
  have hm' : 0 < m := hj'.trans hm
  have ht : S78.stageScale (factor g) j m = level g j m := (level_formula hj m).symm
  have ht₀ : S78.stageScale (factor g) (startDepth g) m = initial g m :=
    (level_formula le_rfl m).symm.trans (level_start g m)
  have he := hpos.damped
  rw [← ht] at he
  have hentry := entry_of_initial he hpos.matrix hb h.p h.inv
  have hfour := split_fourier hd hj' hm hu h.large h.mass h.l he hpos.matrix hb hm₀ hf
  have hcomp := split_comparable_initial hm' hu h.mass h.lower h.upper h.bound
    h.norm h.norm' h.one h.room he hpos.matrix hb hm₀ h.p h.inv
  rw [ht] at hentry hfour
  rw [ht,ht₀] at hcomp
  have hphys := hentry.toEntry.physical G.positive
    ⟨hθ.1,hθ.2.trans (by norm_num : (5:ℝ)/8 ≤ 3/4)⟩ (one_le_two.trans h.large) hsym hherm ξ
  refine ⟨rfl,hphys,hθ.2,hentry.toEntry.start hm₀,hfour,split_rows hm₀ hentry.rows,
    hξ,hhops,hentry.metric,?_⟩
  rw [G.site,G.energy]
  exact hcomp hphys

end Anderson.Scheduling.Schedule.Replay.StageBoxes
