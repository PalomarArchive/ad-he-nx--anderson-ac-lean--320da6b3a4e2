module

public import General.ConcreteDecayPivot
public import General.ConcreteDecaySpatial
public import General.ConcreteDecayReplay

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Entering the clearing trial from the replay of the preceding stages.
A failed or still unvisited component can be marked inactive in the
commit mask. The metric therefore does not assume that any later
trial succeeds. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {d m j : ℕ} {g t : ℝ} {U A L F : Sites d m}
  {B : Finset U} {r : Ω → U → ℂ} {g0 : Ω → Matrix U U ℂ}
  {order : U ≃ Fin (Fintype.card U)} {M : Inspections d m} {z : Torus d m}

theorem prefix_of_mask (hz : z ∈ F) (hU : U = L \ removed j A L M F)
    (hB : B.Nonempty) (hchoose : ∀ b : U, b ∈ B ↔ b.val ∈ group j A z)
    (hsize : ∀ c ∉ F, (M c).card ≤ heatLimit t) :
    Prefix A L M F z j U B t := by
  refine ⟨hB,hchoose,hsize,?_⟩
  intro x hx
  rw [hU] at hx
  rcases Finset.mem_union.mp (covered j A L M F hx) with hL|h
  · exact Or.inl hL
  obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp h
  exact Or.inr ⟨c,fun he => by subst c; simp [patch,hz] at hc,hc⟩

theorem prefix_first (hB : B.Nonempty)
    (hchoose : ∀ b : U, b ∈ B ↔ b.val ∈ group j A z) :
    Prefix A U (fun _ => ∅) ∅ z j U B t := by
  exact ⟨hB,hchoose,by simp,fun _ h => Or.inl h⟩

theorem group_radius (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hj : startDepth g ≤ j)
    (hm : j+2 ≤ m) (hj' : 9 ≤ j) {x y : Torus d m}
    (hx : x ∈ group j A z) (hy : y ∈ group j A z) :
    physicalDistance d m x y ≤ level g j m ^ (-(9:ℝ)) := by
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,he'⟩ := Finset.mem_filter.mp hy
  let a : A := ⟨x,core_sub A j hx⟩
  let b : A := ⟨y,core_sub A j hy⟩
  have hc := (Snapshot.mem_small A j a).mp (core_small A j hx)
  have hR : 0 ≤ separationRadius j := by unfold separationRadius; positivity
  have hr := Snapshot.component_radius A _ hR a b (Snapshot.cutoff d j m) hc
    (same_centre j A (x := a) (y := b) (he.trans he'.symm))
  rw [level_formula hj]
  refine AgentS78Geo.stage_core_radius (factor g) j m d (factor_range hg hs) hm hj' hd _
    (hr.trans (mul_le_mul_of_nonneg_right ?_ hR))
  have hf := (factor_range hg hs).2
  have ht : 0 < stageScale (factor g) j m := by
    rw [show stageScale (factor g) j m = level g j m from (level_formula hj m).symm]
    exact level_pos hg _ _
  have hu : stageScale (factor g) j m ≤ stageScale 1 j m :=
    add_le_add (div_le_div_of_nonneg_right hf (by positivity))
      (div_le_div_of_nonneg_right hf (by positivity))
  exact (Nat.floor_le (by unfold stageScale; positivity : 0 ≤ stageScale 1 j m ^ (-nu d))).trans
    (Real.rpow_le_rpow_of_nonpos ht hu (neg_nonpos.mpr (nu_range hd).1.le))

/-- The trial supplies all geometric hypotheses of the Section 6
concentration estimates. Its tail constant K may be enlarged freely. -/
theorem Prefix.geometry {c K c₀ K₀ : ℝ}
    (p : Prefix A L M F z (j+1) U B (level g (j+1) m))
    (q : S6.StoppedTrial (Ω := Ω) B (level g (j+1) m) r g0 order)
    (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hn : 9 ≤ startDepth g)
    (hj : startDepth g ≤ j) (hm : j+1+2 ≤ m) (h : initial g m ≤ smallLevel)
    (hc₀ : 0 < c₀) (hc : c ≤ SolS6.localizationRate d c₀)
    (hk : (2 : ℝ)^d ≤ K) (hk' : 4 / (3 * c₀) ≤ K)
    (hp : PhysicalTrial q c₀ K₀)
    (hold : ∀ u v, slope j * physicalDistance d m u v - error (level g j m) ≤
      terminalDistance (nnGraph d m) Lᶜ u v) :
    TrialGeometry q d c K 9 (physicalDist U) (collapsed q) (inspectionRadius (j+1)) := by
  have hj' : startDepth g ≤ j+1 := by omega
  have ht1 := ((level_le_start hg hj' m).trans h).trans smallLevel_le_one
  refine hp.geometry hd (by omega) hc₀ (level_pos hg _ _) ht1 hc hk hk'
    (p.metric q hd hg hs (by omega) hj (by omega) h hold) ?_ ?_
  · rw [level_formula hj']
    exact AgentS78Geo.stage_ell_bounds (factor g) _ _ (factor_range hg hs) hm
  · obtain ⟨b,hb⟩ := p.nonempty
    exact ⟨b,fun y hy => group_radius hd hg hs hj' hm (by omega)
      ((p.chosen b).mp hb) ((p.chosen y).mp hy)⟩

variable {P : Law} {H : ℝ} (W : Split P (rarity d))
variable (T : ∀ b : Block d m g, PreScore b H) (V : Anchors d m g)
variable (J : Journal d m) (R : Record d m)

/-- The only information about the previous stages needed for the
geometry is the cap on their committed inspections. -/
theorem replay_geometry {c K c₀ K₀ : ℝ} (ω : Sample d m)
    (hb : CountBound J R g ω)
    (p : Prefix A (states W T V J R j ω).live M F z (j+1) U B (level g (j+1) m))
    (q : S6.StoppedTrial (Ω := Ω) B (level g (j+1) m) r g0 order)
    (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hn : 9 ≤ startDepth g)
    (hj : startDepth g ≤ j) (hm : 4*startDepth g ≤ m) (hj' : j+1+2 ≤ m)
    (h : initial g m ≤ smallLevel) (hc₀ : 0 < c₀) (hc : c ≤ SolS6.localizationRate d c₀)
    (hk : (2 : ℝ)^d ≤ K) (hk' : 4 / (3 * c₀) ≤ K) (hp : PhysicalTrial q c₀ K₀) :
    TrialGeometry q d c K 9 (physicalDist U) (collapsed q) (inspectionRadius (j+1)) :=
  p.geometry q hd hg hs hn hj hj' h hc₀ hc hk hk' hp
    (states_metric_strong W T V J R hd hg hs (by omega) hm h ω hb hj (by omega))

end Anderson.Scheduling.Schedule.Replay.Metric
