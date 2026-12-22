module

public import General.ConcreteDecayTrial
public import General.ConcreteDecayWave

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! Locality of an adaptive clearing at any point in a wave. An arbitrary
subset of the other components may have been committed earlier. The
complement of the current live set only has to be covered by those
patches and the old terminal set. Current heat pivots form a provisional
group. Its size alone suffices until their locality has been proved. -/
noncomputable section
namespace Anderson.Scheduling.Schedule.Replay.Metric
open AndersonAC AndersonAC.S78 Scales Split History CT
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {d m j : ℕ} {g t : ℝ} {U : Sites d m}
  {B : Finset U} {r : Ω → U → ℂ} {g0 : Ω → Matrix U U ℂ}
  {order : U ≃ Fin (Fintype.card U)}

def edits (q : S6.StoppedTrial (Ω := Ω) B t r g0 order) (k : ℕ) (ω : Ω) : Sites d m :=
  (Finset.range k).image fun l => (q.pivot l ω).val

theorem edits_size (q : S6.StoppedTrial (Ω := Ω) B t r g0 order) (k : ℕ) (ω : Ω)
    (hk : k ≤ q.stop ω) : (edits q k ω).card ≤ heatLimit t := by
  have he : S6.heatLimit t = heatLimit t := by
    unfold S6.heatLimit heatLimit S6.eh heatExponent S6.delta AndersonAC.S78.delta
    norm_num
  rw [← he]
  exact Finset.card_image_le.trans (by rw [Finset.card_range]; exact hk.trans (q.finite_stop ω))

theorem close_to_core (hB : B.Nonempty) (x : U)
    (hx : S6.distanceToCore (physicalDist U) B x < inspectionRadius j / 2) :
    ∃ b ∈ B, physicalDistance d m b.val x.val ≤ inspectionRadius j := by
  unfold S6.distanceToCore at hx
  rw [dite_eq_left hB] at hx
  obtain ⟨b,hb,he⟩ := Finset.exists_mem_eq_inf' hB (physicalDist U x)
  rw [he] at hx
  refine ⟨b,hb,?_⟩
  rw [physicalDistance,SimpleGraph.dist_comm]
  exact hx.le.trans (half_le_self (by unfold inspectionRadius; positivity))

variable (A L : Sites d m) (M : Inspections d m) (F : Sites d m) (z : Torus d m)

/-- The trial core consists of the still active sites of a single
selected component. The earlier commits have other representatives. -/
structure Prefix (j : ℕ) (U : Sites d m) (B : Finset U) (t : ℝ) : Prop where
  nonempty : B.Nonempty
  chosen : ∀ b : U, b ∈ B ↔ b.val ∈ group j A z
  size : ∀ c ∉ F, (M c).card ≤ heatLimit t
  covered : ∀ x ∈ Uᶜ, x ∈ Lᶜ ∨ ∃ c ≠ z, x ∈ patch j A L M F c

variable {A L M F z}

/-- No restriction is needed on the adaptive choice of the preceding
pivots other than locality. The metric comparison therefore holds
before the next pivot, as required by the stopping argument. -/
theorem Prefix.metric
    (p : Prefix A L M F z (j+1) U B (level g (j+1) m))
    (q : S6.StoppedTrial (Ω := Ω) B (level g (j+1) m) r g0 order)
    (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hn : 2 ≤ startDepth g)
    (hj : startDepth g ≤ j) (hm : j+1 ≤ m) (h : initial g m ≤ smallLevel)
    (hold : ∀ u v, slope j * physicalDistance d m u v - error (level g j m) ≤
      terminalDistance (nnGraph d m) Lᶜ u v) : LocalMetric q (j+1) := by
  intro k ω hk hprior u v
  let O : Inspections d m := fun a =>
    if a = z then edits q k ω else patch (j+1) A L M F a
  let T := Uᶜ ∪ edits q k ω
  have hsize (a : Torus d m) : (O a).card ≤ cap (j+1) (level g (j+1) m) := by
    unfold O
    split
    · exact (edits_size q k ω hk).trans (Nat.le_add_left _ _)
    · exact patch_size (j+1) A L M F hd p.size a
  have hnear (a : Torus d m) (x : Torus d m) (hx : x ∈ O a) :
      ∃ y ∈ core A (j+1), centre A (j+1) y = a ∧
        physicalDistance d m y x ≤ inspectionRadius (j+1) := by
    unfold O at hx
    split at hx
    · rename_i he
      subst a
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,hb'⟩ := close_to_core p.nonempty _ (hprior l (Finset.mem_range.mp hl))
      obtain ⟨hc,he⟩ := Finset.mem_filter.mp ((p.chosen b).mp hb)
      exact ⟨b.val,hc,he,hb'⟩
    · exact near _ _ _ _ _ hx
  have hsep : ∀ a b, a ≠ b → ∀ x ∈ O a, ∀ y ∈ O b,
      separationRadius (j+1) - 2*inspectionRadius (j+1) ≤ physicalDistance d m x y :=
    fun a b hab x hx y hy => separate_points (j+1) A hab (hnear a x hx) (hnear b y hy)
  have hT : T ⊆ Lᶜ ∪ Finset.univ.biUnion O := by
    intro x hx
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hx with hu|he
    · rcases p.covered x hu with hL|⟨a,ha,ha'⟩
      · exact Or.inl hL
      exact Or.inr (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,by simpa [O,ha] using ha'⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,by simpa [O] using he⟩)
  refine le_trans ?_ (metric_extension j L hg hs hn hj hm h O T hsize hsep hT hold u v)
  rw [physicalDist,show physicalDistance d m u.val v.val / 2 =
    1 / 2 * physicalDistance d m u.val v.val by ring,show -(103/100:ℝ) = -1.03 by norm_num]
  exact sub_le_sub (mul_le_mul_of_nonneg_right (half_le (j+1)) (Nat.cast_nonneg _)) le_rfl

/-- A close exterior site cannot be an old pending site from another
component. In particular its clearing value is drawn from an unmarked site. -/
theorem Prefix.external (p : Prefix A L M F z j U B t) (x : U) (hx : x ∉ B)
    (hnear : S6.distanceToCore (physicalDist U) B x < inspectionRadius j / 2) :
    x.val ∉ A := by
  intro ha
  obtain ⟨b,hb,hbx⟩ := close_to_core p.nonempty _ hnear
  obtain ⟨hc,he⟩ := Finset.mem_filter.mp ((p.chosen b).mp hb)
  let a : A := ⟨b.val,core_sub A j hc⟩
  let y : A := ⟨x.val,ha⟩
  have hconn := close_connected A j (x := a) (y := y) (hbx.trans (ins_le_sep j))
  have hs := (Snapshot.small_closed A j hconn).mp (core_small A j hc)
  apply hx
  apply (p.chosen x).mpr
  refine Finset.mem_filter.mpr ⟨?_,(centre_constant hconn).symm.trans he⟩
  unfold core at hc ⊢
  split at hc
  · rename_i h
    rw [ite_eq_left h]
    exact hs
  · simp at hc

theorem Prefix.locality {c K : ℝ}
    (p : Prefix A L M F z (j+1) U B (level g (j+1) m))
    (q : S6.StoppedTrial (Ω := Ω) B (level g (j+1) m) r g0 order)
    (hd : 1 ≤ d) (hg : 0 < g) (hs : g ≤ 1) (hn : 2 ≤ startDepth g)
    (hj : startDepth g ≤ j) (hm : j+1+2 ≤ m)
    (h : initial g m ≤ smallLevel) (hc : 0 < c) (ht : level g (j+1) m < pivotScale d c K)
    (hp : PhysicalTrial q c K)
    (hold : ∀ u v, slope j * physicalDistance d m u v - error (level g j m) ≤
      terminalDistance (nnGraph d m) Lᶜ u v)
    (k : ℕ) (ω : Ω) (hk : k < q.stop ω) :
    S6.distanceToCore (physicalDist U) B (q.pivot k ω) < inspectionRadius (j+1) / 2 ∧
      (q.pivot k ω).val ∉ A := by
  have hm' := p.metric q hd hg hs hn hj (by omega) h hold
  have hell : (1 / 256) * level g (j+1) m ^ (-4 : ℤ) ≤ inspectionRadius (j+1) := by
    rw [level_formula (by omega : startDepth g ≤ j+1)]
    exact (AgentS78Geo.stage_ell_bounds (factor g) _ _ (factor_range hg hs) hm).1
  have hnear := hp.pivots (by omega) hc (level_pos hg _ _) ht hell hm' k ω hk
  obtain ⟨_,hnot,_⟩ := q.heat k ω hk
  exact ⟨hnear,p.external _ hnot hnear⟩

end Anderson.Scheduling.Schedule.Replay.Metric
